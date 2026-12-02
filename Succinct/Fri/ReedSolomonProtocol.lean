module

public import Succinct.Fri.FieldCode
public import Succinct.Fri.FRICompletenessDecomposition

public section

noncomputable section
open scoped BigOperators ENNReal

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {k s : ℕ}

/-- Evaluations of polynomials with fewer than `s` coefficients. -/
@[expose]
def rsSpace (a : Vec F k) (s : ℕ) : Submodule F (Vec F k) where
  carrier := {v | ∃ c : Fin s → F, v = reedSolomonEval a c}
  zero_mem' := ⟨0, by ext; simp [reedSolomonEval]⟩
  add_mem' := by
    rintro v w ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨c + d, by ext; simp [reedSolomonEval, add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro r v ⟨c, rfl⟩
    exact ⟨r • c, by ext; simp [reedSolomonEval, Finset.mul_sum, mul_assoc]⟩

/-- Even coefficients of an even-length coefficient vector. -/
@[expose]
def rsEven (c : Fin (2 * s) → F) : Fin s → F :=
  fun j => c ⟨2 * j.val, by omega⟩

/-- Odd coefficients of an even-length coefficient vector. -/
@[expose]
def rsOdd (c : Fin (2 * s) → F) : Fin s → F :=
  fun j => c ⟨2 * j.val + 1, by omega⟩

lemma rs_split_eval (c : Fin (2 * s) → F) (x : F) :
    (∑ j, c j * x ^ j.val) =
      (∑ j, rsEven c j * (x ^ 2) ^ j.val) + x * (∑ j, rsOdd c j * (x ^ 2) ^ j.val) := by
  have h := eval_split_even_odd_core c x
  have he : (∑ j : Fin ((2 * s + 1) / 2), coeffsEven c j * (x ^ 2) ^ j.val) =
      ∑ j : Fin s, rsEven c j * (x ^ 2) ^ j.val := by
    refine Fintype.sum_equiv (finCongr (by omega : (2 * s + 1) / 2 = s)) _ _ ?_
    intro j
    rfl
  have ho : (∑ j : Fin ((2 * s) / 2), coeffsOdd c j * (x ^ 2) ^ j.val) =
      ∑ j : Fin s, rsOdd c j * (x ^ 2) ^ j.val := by
    refine Fintype.sum_equiv (finCongr (by omega : (2 * s) / 2 = s)) _ _ ?_
    intro j
    rfl
  rwa [he, ho] at h

/-- The polynomial even/odd decomposition on a paired domain `(a, -a)`. -/
theorem rs_halving_decomposition (a : Vec F k) (c : Fin (2 * s) → F) :
    reedSolomonEval (Fin.append a (-a)) c =
      Fin.append
        (fun i => reedSolomonEval (fun j => a j ^ 2) (rsEven c) i +
          a i * reedSolomonEval (fun j => a j ^ 2) (rsOdd c) i)
        (fun i => reedSolomonEval (fun j => a j ^ 2) (rsEven c) i -
          a i * reedSolomonEval (fun j => a j ^ 2) (rsOdd c) i) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [reedSolomonEval, Fin.append_left] using rs_split_eval c (a j)
  · simpa only [reedSolomonEval, Fin.append_right, Pi.neg_apply, neg_sq, neg_mul,
      sub_eq_add_neg] using rs_split_eval c (-a j)

lemma rs_join_mem (a : Vec F k) (x y : Vec F k)
    (hx : x ∈ rsSpace (fun i => a i ^ 2) s) (hy : y ∈ rsSpace (fun i => a i ^ 2) s) :
    Fin.append (fun i => x i + a i * y i) (fun i => x i - a i * y i) ∈
      rsSpace (Fin.append a (-a)) (2 * s) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  let b : Fin (2 * s) → F := fun i =>
    if i.val % 2 = 0 then c ⟨i.val / 2, by omega⟩ else d ⟨i.val / 2, by omega⟩
  have he : rsEven b = c := by ext i; simp [rsEven, b]
  have ho : rsOdd b = d := by
    ext i
    simp only [rsOdd, b]
    rw [ite_eq_right (by omega : (2 * i.val + 1) % 2 ≠ 0)]
    congr 1
    apply Fin.ext
    dsimp
    omega
  refine ⟨b, ?_⟩
  rw [rs_halving_decomposition, he, ho]

theorem rs_halving_basis_aligned (a : Vec F k) (q : ℕ) :
    BasisAligned (halvingT₀ k) (halvingT₁ a)
      (rsSpace (Fin.append a (-a)) (2 * s)) (rsSpace (fun i => a i ^ 2) s) q (2 * q) :=
  halving_basis_aligned a _ _ q (fun x hx y hy => rs_join_mem a x y hx hy)

theorem rs_halving_splits (a : Vec F k) (v : Vec F (k + k))
    (hv : v ∈ rsSpace (Fin.append a (-a)) (2 * s)) :
    ∃ X : Mat F k 2, (∀ j, col X j ∈ rsSpace (fun i => a i ^ 2) s) ∧
      reconstruct (halvingT₀ k) (halvingT₁ a) X = v := by
  obtain ⟨c, rfl⟩ := hv
  let x := reedSolomonEval (fun i => a i ^ 2) (rsEven c)
  let y := reedSolomonEval (fun i => a i ^ 2) (rsOdd c)
  refine ⟨fun i j => ![x i, y i] j, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨rsEven c, rfl⟩
    · exact ⟨rsOdd c, rfl⟩
  · have h := reconstruct_halving a (show Mat F k 2 from fun i j => ![x i, y i] j)
    exact h.trans (rs_halving_decomposition a c).symm

/-- The Reed-Solomon subspace has distance at least `k - s + 1` at distinct points. -/
theorem rsSpace_distance (a : Vec F k) (ha : Function.Injective a)
    (hs : 0 < s) (hle : s ≤ k) :
    ((k - s + 1 : ℕ) : WithTop ℕ) ≤ subspaceDistance (rsSpace a s) := by
  apply le_sInf
  rintro w ⟨v, ⟨c, rfl⟩, hv, rfl⟩
  let p : Polynomial F := ∑ j : Fin s, Polynomial.monomial j.val (c j)
  have heval (x : F) : p.eval x = ∑ j, c j * x ^ j.val := by
    simp [p, Polynomial.eval_finsetSum]
  have hp : p ≠ 0 := by
    intro hz
    apply hv
    ext i
    have h := heval (a i)
    simpa [hz, reedSolomonEval] using h.symm
  have hdeg : p.natDegree ≤ s - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  let zeros := Finset.univ.filter fun i => reedSolomonEval a c i = 0
  have hroots : zeros.image a ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change p.eval (a i) = 0
    rw [heval]
    exact (Finset.mem_filter.mp hi).2
  have hz : zeros.card ≤ s - 1 := by
    calc
      _ = (zeros.image a).card := (Finset.card_image_of_injective _ ha).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ p.natDegree := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      _ ≤ s - 1 := hdeg
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin k))) (fun i => reedSolomonEval a c i = 0)
  have hw : k - s + 1 ≤ weightVec (reedSolomonEval a c) := by
    change (Finset.univ.filter fun i => reedSolomonEval a c i = 0).card ≤ s - 1 at hz
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    simp [weightVec, Fintype.card_subtype] at hc hz ⊢
    omega
  exact_mod_cast hw

/-- The recursive prover's even/odd columns give the existing `friFold` operation.
The domain is written with adjacent pairs here, rather than the block order used by `rsSpace`. -/
theorem rs_honest_fold_eq (points : Vec F (2 * k)) (a : Vec F k)
    (c : Fin (2 * s) → F) (alpha : F) (hk : 0 < k)
    (hpos : ∀ j : Fin k, points ⟨2 * j.val, by omega⟩ = a j)
    (hneg : ∀ j : Fin k, points ⟨2 * j.val + 1, by omega⟩ = -a j)
    (ha : ∀ j, a j ≠ 0) (h2 : (2 : F) ≠ 0) :
    (fun j : Fin k => friFold (reedSolomonEval points c) alpha points (by omega)
      ⟨j.val, by omega⟩) =
      reedSolomonEval (fun i => a i ^ 2) (fun i => rsEven c i + alpha * rsOdd c i) := by
  ext j
  let E := reedSolomonEval (fun i => a i ^ 2) (rsEven c) j
  let O := reedSolomonEval (fun i => a i ^ 2) (rsOdd c) j
  have hp : reedSolomonEval points c ⟨2 * j.val, by omega⟩ = E + a j * O := by
    simpa [reedSolomonEval, hpos j, E, O] using rs_split_eval c (a j)
  have hn : reedSolomonEval points c ⟨2 * j.val + 1, by omega⟩ = E - a j * O := by
    simpa [reedSolomonEval, hneg j, E, O, neg_sq, sub_eq_add_neg] using rs_split_eval c (-a j)
  have heval : reedSolomonEval (fun i => a i ^ 2)
      (fun i => rsEven c i + alpha * rsOdd c i) j = E + alpha * O := by
    simp [reedSolomonEval, E, O, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [heval]
  change (reedSolomonEval points c ⟨2 * j.val, by omega⟩ +
    reedSolomonEval points c ⟨2 * j.val + 1, by omega⟩) / 2 + alpha *
    (reedSolomonEval points c ⟨2 * j.val, by omega⟩ -
      reedSolomonEval points c ⟨2 * j.val + 1, by omega⟩) /
      (2 * points ⟨2 * j.val, by omega⟩) = E + alpha * O
  rw [hp, hn, hpos]
  exact friFold_algebraic_identity E O (a j) alpha (ha j) h2

/-- The usual FRI fold lies in precisely the RS subspace used by the recursive model. -/
theorem rs_honest_fold_mem (points : Vec F (2 * k)) (a : Vec F k)
    (c : Fin (2 * s) → F) (alpha : F) (hk : 0 < k)
    (hpos : ∀ j : Fin k, points ⟨2 * j.val, by omega⟩ = a j)
    (hneg : ∀ j : Fin k, points ⟨2 * j.val + 1, by omega⟩ = -a j)
    (ha : ∀ j, a j ≠ 0) (h2 : (2 : F) ≠ 0) :
    (fun j : Fin k => friFold (reedSolomonEval points c) alpha points (by omega)
      ⟨j.val, by omega⟩) ∈ rsSpace (fun i => a i ^ 2) s :=
  ⟨fun i => rsEven c i + alpha * rsOdd c i,
    rs_honest_fold_eq points a c alpha hk hpos hneg ha h2⟩

/-- A repeated-squaring Reed-Solomon chain with the distance and threshold conditions
needed at each reduction. The parent domain is `(a, -a)` and the child domain is `a²`. -/
inductive RSFriSystem (F : Type*) [Field F] [DecidableEq F] :
    {k s : ℕ} → Vec F k → ℕ → Type _ where
  | terminal {k : ℕ} (a : Vec F k) (s q : ℕ) : RSFriSystem F (s := s) a q
  | step {k s : ℕ} (a : Vec F k) (q₀ q t : ℕ)
      (next : RSFriSystem F (s := s) (fun i => a i ^ 2) q) :
      RSFriSystem F (s := 2 * s) (Fin.append a (-a)) q₀

namespace RSFriSystem

variable {a : Vec F k} {q₀ : ℕ}

/-- Numeric distance conditions on each squared domain and tolerance. -/
@[expose]
def Valid : {k s : ℕ} → {a : Vec F k} → {q : ℕ} → RSFriSystem F (s := s) a q → Prop
  | _, _, _, _, .terminal .. => True
  | _, _, _, _, @RSFriSystem.step _ _ _ k s a q₀ q _ next =>
      0 < s ∧ s ≤ k ∧ Function.Injective (fun i => a i ^ 2) ∧
        4 * q < k - s + 1 ∧ 3 * q ≤ q₀ ∧ Valid next

/-- Instantiate generalized FRI with Reed-Solomon subspaces and the halving blocks. -/
@[expose]
def toFriSystem : {k s : ℕ} → {a : Vec F k} → {q : ℕ} →
    RSFriSystem F (s := s) a q → FriSystem F k (rsSpace a s) q
  | k, s, a, q, .terminal .. => .terminal k (rsSpace a s) q
  | _, _, _, _, .step a q₀ q t next =>
      .step _ _ q₀ q t (halvingT₀ _) (halvingT₁ a) (toFriSystem next)

/-- The concrete RS distance and halving lemmas discharge generalized FRI's hypotheses. -/
theorem valid (P : RSFriSystem F (s := s) a q₀) (hvalid : Valid P) :
    FriSystem.Valid P.toFriSystem := by
  induction P with
  | terminal => trivial
  | step a q₀ q t next ih =>
    obtain ⟨hs, hle, ha, hq, hthreshold, hnext⟩ := hvalid
    exact ⟨by omega,
      (WithTop.coe_lt_coe.mpr hq).trans_le (rsSpace_distance _ ha hs hle),
      rs_halving_basis_aligned a q, hthreshold, ih hnext⟩

theorem splits (P : RSFriSystem F (s := s) a q₀) : FriSystem.Splits P.toFriSystem := by
  induction P with
  | terminal => trivial
  | step a q₀ q t next ih =>
    exact ⟨fun y hy => rs_halving_splits a y hy, ih⟩

/-- Completeness for the full recursive Reed-Solomon protocol, for every challenge transcript. -/
theorem fri_rs_completeness {m : ℕ} (G : Mat F m 2)
    (P : RSFriSystem F (s := s) a q₀) (y : Vec F k) (hy : y ∈ rsSpace a s) :
    ∃ strategy : FriSystem.Strategy m P.toFriSystem,
      ∀ ω, FriSystem.Accept G P.toFriSystem strategy y ω :=
  FriSystem.completeness G P.toFriSystem P.splits y hy

/-- Soundness for the same recursive RS protocol, with the concrete error `1 / |F|`. -/
theorem fri_rs_soundness [Fintype F] (P : RSFriSystem F (s := s) a q₀) (hvalid : Valid P)
    (strategy : FriSystem.Strategy (Fintype.card F) P.toFriSystem) (y : Vec F k) :
    Succinct.Prob.ProbImpEv (FriSystem.randomness (Fintype.card F) P.toFriSystem)
      {ω | FriSystem.Accept (friFieldGenerator F) P.toFriSystem strategy y ω}
      {_ω | vectorClose y (rsSpace a s) q₀}
      ((FriSystem.parameters P.toFriSystem).map (fun b =>
        ((b.2.1 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F +
          (1 - ((b.2.1 + 1 : ℕ) : ℝ≥0∞) / b.1) ^ b.2.2)).sum := by
  have h := FriSystem.generalized_fri_soundness (friFieldGenerator F) (Fintype.card F - 1)
    (friFieldGenerator_distance F) Fintype.card_pos (Nat.sub_le _ _) P.toFriSystem (P.valid hvalid) strategy y
  simpa only [FriSystem.error_eq_parameter_sum, friFieldGenerator_error, mul_one_div] using h

end RSFriSystem

end SuccinctProofs
