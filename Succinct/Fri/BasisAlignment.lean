module

public import Succinct.Fri.SubspaceCheck
public import Mathlib.Algebra.BigOperators.Fin

public section

noncomputable section
open scoped BigOperators

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {n k : ℕ}

/-- Reconstruct the larger vector from the two prover columns. -/
@[expose]
def reconstruct (T₀ T₁ : Mat F n k) (X : Mat F k 2) : Vec F n :=
  Matrix.mulVec T₀ (col X 0) + Matrix.mulVec T₁ (col X 1)

/-- Basis alignment as used in §4.1.2. -/
@[expose]
def BasisAligned (T₀ T₁ : Mat F n k)
    (V : Submodule F (Vec F n)) (V' : Submodule F (Vec F k)) (q q' : ℕ) : Prop :=
  ∀ X : Mat F k 2, qCloseToSubspace X V' q → vectorClose (reconstruct T₀ T₁ X) V q'

lemma vectorClose_triangle (V : Submodule F (Vec F n)) (y z : Vec F n)
    (q q' : ℕ) (hz : vectorClose z V q) (hy : weightVec (y - z) ≤ q') :
    vectorClose y V (q + q') := by
  obtain ⟨v, hv, hdist⟩ := hz
  refine ⟨v, hv, ?_⟩
  have heq : y - v = (y - z) + (z - v) := by abel
  rw [heq]
  have := weightVec_triangle (y - z) (z - v)
  omega

/-- The repeated identity block `[I; I]`. -/
@[expose]
def halvingT₀ (k : ℕ) : Mat F (k + k) k :=
  fun i j => Fin.append (fun r => if r = j then 1 else 0)
    (fun r => if r = j then 1 else 0) i

/-- The signed diagonal block `[D; -D]`. -/
@[expose]
def halvingT₁ (a : Vec F k) : Mat F (k + k) k :=
  fun i j => Fin.append (fun r => if r = j then a r else 0)
    (fun r => if r = j then -a r else 0) i

lemma weightVec_eq_sum (x : Vec F n) :
    weightVec x = ∑ i, if x i ≠ 0 then 1 else 0 := by
  simp [weightVec, Fintype.card_subtype, Finset.sum_ite]

lemma weightVec_append (x y : Vec F k) :
    weightVec (Fin.append x y) = weightVec x + weightVec y := by
  simp only [weightVec_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma reconstruct_halving (a : Vec F k) (X : Mat F k 2) :
    reconstruct (halvingT₀ k) (halvingT₁ a) X =
      Fin.append (fun i => X i 0 + a i * X i 1) (fun i => X i 0 - a i * X i 1) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [reconstruct, halvingT₀, halvingT₁, Matrix.mulVec, dotProduct, col]
  · simp only [reconstruct, halvingT₀, halvingT₁, Matrix.mulVec, dotProduct,
      Pi.add_apply, col, Fin.append_right]
    simp [sub_eq_add_neg]

/-- The FRI halving blocks are `(q, 2q)`-basis-aligned (Appendix D).
Only inclusion of the reconstructed codewords is needed for this direction. -/
theorem halving_basis_aligned (a : Vec F k)
    (V : Submodule F (Vec F (k + k))) (V' : Submodule F (Vec F k)) (q : ℕ)
    (hmem : ∀ x ∈ V', ∀ y ∈ V',
      Fin.append (fun i => x i + a i * y i) (fun i => x i - a i * y i) ∈ V) :
    BasisAligned (halvingT₀ k) (halvingT₁ a) V V' q (2 * q) := by
  intro X hX
  obtain ⟨Y, hY, hrows⟩ := hX
  refine ⟨reconstruct (halvingT₀ k) (halvingT₁ a) Y, ?_, ?_⟩
  · rw [reconstruct_halving]
    exact hmem (col Y 0) (hY 0) (col Y 1) (hY 1)
  · have heq : reconstruct (halvingT₀ k) (halvingT₁ a) X -
        reconstruct (halvingT₀ k) (halvingT₁ a) Y =
        reconstruct (halvingT₀ k) (halvingT₁ a) (X - Y) := by
      simp only [reconstruct, col, Matrix.sub_mulVec]
      ext i
      simp [Matrix.mulVec, dotProduct, col, Finset.sum_sub_distrib, mul_sub]
      ring
    rw [heq, reconstruct_halving, weightVec_append]
    have hhalf (f : Fin k → F → F → F) (hf : ∀ i, f i 0 0 = 0) :
        weightVec (fun i => f i ((X - Y) i 0) ((X - Y) i 1)) ≤ nonZeroRows (X - Y) := by
      simp only [weightVec, nonZeroRows, Fintype.card_subtype]
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hz
      have hz₀ : (X - Y) i 0 = 0 := congr_fun hz 0
      have hz₁ : (X - Y) i 1 = 0 := congr_fun hz 1
      exact hi (by rw [hz₀, hz₁, hf])
    have h₀ := hhalf (fun i x y => x + a i * y) (by simp)
    have h₁ := hhalf (fun i x y => x - a i * y) (by simp)
    omega

end SuccinctProofs
