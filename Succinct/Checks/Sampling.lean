module

public import Succinct.Checks.MatrixSparsity
public import Succinct.Checks.Sparsity

public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {n t : ℕ}

/-- Sampling with replacement makes the probability of missing the support a power. -/
lemma uniform_samples_zero (x : Vec F n) (t : ℕ) :
    uniformOn (Set.univ : Set (Fin t → Fin n)) {ω | ∀ j, x (ω j) = 0} =
      (uniformOn (Set.univ : Set (Fin n)) {i | x i = 0}) ^ t := by
  have hu : uniformOn (Set.univ : Set (Fin t → Fin n)) =
      Measure.pi (fun _ : Fin t => uniformOn (Set.univ : Set (Fin n))) := by
    simpa using (uniformOn_pi (f := fun _ : Fin t => (Set.univ : Set (Fin n))))
  have he : {ω : Fin t → Fin n | ∀ j, x (ω j) = 0} =
      Set.univ.pi (fun _ => {i | x i = 0}) := by ext ω; simp
  rw [hu, he, Measure.pi_pi]
  simp

/-- The multi-sample sparsity check (§3.2.1), including zero samples and empty vectors. -/
theorem multi_sample_sparsity_check (x : Vec F n) (q t : ℕ) :
    Succinct.Prob.ProbImpEv (uniformOn (Set.univ : Set (Fin t → Fin n)))
      {ω | ∀ j, x (ω j) = 0} {_ω | weightVec x ≤ q}
      ((1 - ((q + 1 : ℕ) : ℝ≥0∞) / n) ^ t) := by
  by_cases hx : weightVec x ≤ q
  · simp [Succinct.Prob.ProbImpEv, hx]
  · have hqn : q ≤ n := by
      have hw : weightVec x ≤ n := by
        exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
      omega
    have hs := sparsity_check (x := x) hqn
    simp only [Succinct.Prob.ProbImpEv, hx, Set.ofPred_false, Set.compl_empty,
      Set.inter_univ] at hs ⊢
    rw [uniform_samples_zero]
    simpa only [Nat.cast_add, Nat.cast_one] using pow_le_pow_left' hs t

end SuccinctProofs
