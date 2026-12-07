module

public import Mathlib.Data.Finset.Card
public import Succinct.LinearAlgebra
import Mathlib.InformationTheory.Hamming

public section

noncomputable section

namespace SuccinctProofs

section Hamming
variable {F : Type*} [Field F]
variable [DecidableEq F]  -- needed so `x i ≠ 0` is a decidable predicate
variable {n : ℕ}

/-- Hamming weight (ℓ₀ "norm") of a vector `x : F^n`. -/
@[expose]
def weightVec (x : Vec F n) : ℕ :=
  Fintype.card { i : Fin n | x i ≠ 0 }

scoped notation "∥" x "∥₀" => weightVec x

/-- **Definiteness** -/
lemma weightVec_eq_zero_iff (x : Fin n → F) :
    ∥x∥₀ = 0 ↔ x = 0 := by
  classical
  simp [weightVec, funext_iff]

/-- **0-homogeneity (invariance under nonzero scaling)**:
    for `a ≠ 0`, `weightVec (a • x) = weightVec x`. -/
lemma weightVec_smul_of_ne_zero (a : F) (x : Vec F n) (ha : a ≠ 0) :
    ∥a • x∥₀ = ∥x∥₀ := by
  simp [weightVec, Pi.smul_apply, ha]

@[simp] lemma weightVec_zero {n : ℕ} :
    ∥(0 : Vec F n)∥₀ = 0 := by
  classical
  simp [weightVec]

/-- Triangle inequality for Hamming weight, using Mathlib's Hamming distance. -/
lemma weightVec_triangle (x y : Vec F n) :
    ∥x + y∥₀ ≤ ∥x∥₀ + ∥y∥₀ := by
  simpa [hammingDist_eq_hammingNorm, hammingNorm, weightVec, Fintype.card_subtype,
    ← neg_add, add_comm] using hammingDist_triangle (-x) 0 y

/-- Weight (ℓ₀ "norm") of a set of vectors:
    the minimum Hamming weight of any element, in `WithTop ℕ`
    so that empty sets give `⊤`. -/
@[expose]
def weightSet (S : Set (Vec F n)) : WithTop ℕ :=
  sInf { w : WithTop ℕ | ∃ x ∈ S, w = ∥x∥₀ }

scoped notation "∥" S "∥ₛ" => weightSet S

-- point-set difference: { x - y | y ∈ S }
@[expose]
def vecDiff (x : Vec F n) (S : Set (Vec F n)) : Set (Vec F n) :=
  { z | ∃ y ∈ S, z = fun i => x i - y i }

scoped infixl:70 " -ₛ " => vecDiff

-- The main identity:
lemma weightSet_vecDiff_eq_sInf
    (x : Vec F n) (S : Set (Vec F n)) :
    ∥x -ₛ S∥ₛ
      =
    sInf { w : WithTop ℕ | ∃ y ∈ S, w = ∥x - y∥₀ } := by
  unfold weightSet vecDiff
  simp [Pi.sub_def]

end Hamming
end SuccinctProofs
