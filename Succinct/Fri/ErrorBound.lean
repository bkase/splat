module

public import Succinct.Fri.Recursive
public import Mathlib.Analysis.SpecialFunctions.Exp

public section

noncomputable section
open scoped BigOperators ENNReal

namespace SuccinctProofs

/-- Exponential upper bound on the probability of missing `q + 1` discrepancies. -/
lemma sampling_error_le_exp (n q t : ℕ) (hn : 0 < n) :
    (1 - ((q + 1 : ℕ) : ℝ≥0∞) / n) ^ t ≤
      ENNReal.ofReal (Real.exp (-(t : ℝ) * ((q + 1 : ℕ) : ℝ) / n)) := by
  by_cases hq : q + 1 ≤ n
  · let ratio : ℝ := ((q + 1 : ℕ) : ℝ) / n
    have hratio : 0 ≤ ratio := by positivity
    have hratio' : ratio ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hq)
    have hbase : (1 - ((q + 1 : ℕ) : ℝ≥0∞) / n) = ENNReal.ofReal (1 - ratio) := by
      rw [ENNReal.ofReal_sub _ hratio, ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hbase, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - ratio)]
    apply ENNReal.ofReal_le_ofReal
    have hlin := Real.add_one_le_exp (-ratio)
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ratio)
      (show 1 - ratio ≤ Real.exp (-ratio) by linarith) t
    rw [← Real.exp_nat_mul] at hp
    convert hp using 1 <;> dsimp [ratio] <;> congr 1 <;> ring
  · have hzero : 1 - ((q + 1 : ℕ) : ℝ≥0∞) / n = 0 := by
      apply tsub_eq_zero_of_le
      apply (ENNReal.le_div_iff_mul_le (by simp) (by simp [hn.ne'])).mpr
      simpa using (show (n : ℝ≥0∞) ≤ (q + 1 : ℕ) by exact_mod_cast (by omega : n ≤ q + 1))
    cases t with
    | zero => simp
    | succ t => rw [hzero, zero_pow (Nat.succ_ne_zero _)]; exact bot_le

lemma geometric_thirds_budget (k : ℕ) :
    ∑ i : Fin k, (1 / 3 : ℝ) ^ i.val ≤ 3 / 2 := by
  have heq : ∀ k, ∑ i ∈ Finset.range k, (1 / 3 : ℝ) ^ i =
      (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [Fin.sum_univ_eq_sum_range, heq]
  have : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
  nlinarith

/-- Geometric domain sizes and sample counts imply the budgets used in the closed form.
The inequalities allow integer tolerances obtained by rounding down. -/
lemma geometric_schedule_budgets {k : ℕ} (length tolerance samples : Fin k → ℕ)
    (Q N η : ℝ) (hQ : 0 ≤ Q) (hN : 0 < N) (hη : 0 ≤ η)
    (hlength : ∀ i, (length i : ℝ) = N / 2 ^ i.val)
    (hupper : ∀ i, (tolerance i : ℝ) ≤ Q / 3 ^ i.val)
    (hlower : ∀ i, Q / 3 ^ i.val ≤ (tolerance i + 1 : ℕ))
    (hsamples : ∀ i, η * (3 / 2 : ℝ) ^ i.val ≤ samples i) :
    (∑ i, (tolerance i : ℝ) ≤ (3 / 2 : ℝ) * Q) ∧
    (∀ i, η * Q / N ≤ (samples i : ℝ) * ((tolerance i + 1 : ℕ) : ℝ) / length i) := by
  constructor
  · calc
      _ ≤ ∑ i, Q / 3 ^ i.val := Finset.sum_le_sum fun i _ => hupper i
      _ = Q * ∑ i : Fin k, (1 / 3 : ℝ) ^ i.val := by
        simp [Finset.mul_sum, div_eq_mul_inv, inv_pow]
      _ ≤ Q * (3 / 2) := mul_le_mul_of_nonneg_left (geometric_thirds_budget k) hQ
      _ = _ := by ring
  · intro i
    rw [hlength i]
    have heq : (η * (3 / 2 : ℝ) ^ i.val) * (Q / 3 ^ i.val) / (N / 2 ^ i.val) =
        η * Q / N := by
      rw [div_pow]
      field_simp
    rw [← heq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hsamples i) (hlower i) (by positivity) (by positivity)) (by positivity)

/-- The error sum has the paper's closed form when its threshold and sampling budgets hold.
`Q` sets the first folded tolerance before rounding. With exact thresholds the initial tolerance is `3Q`.
The next lemma derives the budgets from the geometric schedules. -/
theorem fri_error_sum_closed_form {k : ℕ} (length tolerance samples : Fin k → ℕ)
    (δ Q N η : ℝ) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hN : 0 < N) (hη : 0 ≤ η)
    (hlength : ∀ i, 0 < length i)
    (hbudget : ∑ i, (tolerance i : ℝ) ≤ (3 / 2 : ℝ) * Q)
    (hsamples : ∀ i, η * Q / N ≤ (samples i : ℝ) * ((tolerance i + 1 : ℕ) : ℝ) / length i) :
    ∑ i, (((tolerance i + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ +
      (1 - ((tolerance i + 1 : ℕ) : ℝ≥0∞) / length i) ^ samples i) ≤
      ENNReal.ofReal (((3 / 2 : ℝ) * Q + k) * δ + k * Real.exp (-η * Q / N)) := by
  have hsample (i : Fin k) :
      (1 - ((tolerance i + 1 : ℕ) : ℝ≥0∞) / length i) ^ samples i ≤
        ENNReal.ofReal (Real.exp (-η * Q / N)) := by
    apply (sampling_error_le_exp _ _ _ (hlength i)).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul, neg_div] using neg_le_neg (hsamples i)
  calc
    _ ≤ ∑ i, (((tolerance i + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ +
        ENNReal.ofReal (Real.exp (-η * Q / N))) :=
      Finset.sum_le_sum fun i _ => add_le_add le_rfl (hsample i)
    _ = ENNReal.ofReal (((∑ i, ((tolerance i : ℝ) + 1)) * δ) +
        k * Real.exp (-η * Q / N)) := by
      have heq (i : Fin k) :
          ((tolerance i + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ +
            ENNReal.ofReal (Real.exp (-η * Q / N)) =
          ENNReal.ofReal ((((tolerance i + 1 : ℕ) : ℝ) * δ) + Real.exp (-η * Q / N)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_natCast]
      simp_rw [heq]
      rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
      congr 1
      simp [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hc : ∑ i, ((tolerance i : ℝ) + 1) ≤ (3 / 2 : ℝ) * Q + k := by
        simpa [Finset.sum_add_distrib] using add_le_add_right hbudget (k : ℝ)
      exact add_le_add (mul_le_mul_of_nonneg_right hc hδ) le_rfl

namespace FriSystem

variable {F : Type*} [Field F] [DecidableEq F]
variable {n q₀ : ℕ} {V : Submodule F (Vec F n)}

/-- End-to-end soundness with the closed-form geometric-schedule bound (§4.2).
Round indices start at zero, so `Q` is the first folded tolerance and `N` the initial length. -/
theorem generalized_fri_soundness_closed_form {m : ℕ} (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (P : FriSystem F n V q₀) (hvalid : Valid P) (strategy : Strategy m P) (y : Vec F n)
    (Q N η : ℝ) (hQ : 0 ≤ Q) (hN : 0 < N) (hη : 0 ≤ η)
    (hlength : ∀ i : Fin (parameters P).length, ((parameters P).get i).1 > 0)
    (hsize : ∀ i : Fin (parameters P).length, (((parameters P).get i).1 : ℝ) = N / 2 ^ i.val)
    (hupper : ∀ i : Fin (parameters P).length, (((parameters P).get i).2.1 : ℝ) ≤ Q / 3 ^ i.val)
    (hlower : ∀ i : Fin (parameters P).length, Q / 3 ^ i.val ≤ (((parameters P).get i).2.1 + 1 : ℕ))
    (hsamples : ∀ i : Fin (parameters P).length, η * (3 / 2 : ℝ) ^ i.val ≤ ((parameters P).get i).2.2) :
    Succinct.Prob.ProbImpEv (randomness m P) {ω | Accept G P strategy y ω}
      {_ω | vectorClose y V q₀}
      (ENNReal.ofReal (((3 / 2 : ℝ) * Q + (parameters P).length) * (1 - (d : ℝ) / m) +
        (parameters P).length * Real.exp (-η * Q / N))) := by
  apply (generalized_fri_soundness G d hG hm hd P hvalid strategy y).trans
  obtain ⟨hbudget, hsample⟩ := geometric_schedule_budgets
    (fun i => ((parameters P).get i).1) (fun i => ((parameters P).get i).2.1)
    (fun i => ((parameters P).get i).2.2) Q N η hQ hN hη hsize hupper hlower hsamples
  have hδ : 0 ≤ 1 - (d : ℝ) / m := by
    have : (d : ℝ) / m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hd)
    linarith
  have hcast : ENNReal.ofReal (1 - (d : ℝ) / m) = 1 - (d : ℝ≥0∞) / m := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hb := fri_error_sum_closed_form
    (fun i => ((parameters P).get i).1) (fun i => ((parameters P).get i).2.1)
    (fun i => ((parameters P).get i).2.2) (1 - (d : ℝ) / m) Q N η hδ hQ hN hη
    hlength hbudget hsample
  rw [hcast] at hb
  rw [error_eq_parameter_sum]
  have heq : ∀ (l : List (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → ℝ≥0∞),
      (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
    intro l f
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [heq]
  exact hb

end FriSystem

end SuccinctProofs
