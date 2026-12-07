module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Topology.Algebra.Polynomial

public section

noncomputable section
open scoped BigOperators
open Matrix

namespace SuccinctProofs

/-! ## Linear algebra on `F^n` and `F^{m×n}` -/

section LinearAlgebra

variable {F : Type*} [Field F]

/-- Column vectors of length `n` over `F`. We use functions `Fin n → F`. -/
abbrev Vec (F : Type*) (n : ℕ) := Fin n → F

/-- `m × n` matrices over `F` with row indices `Fin m` and column indices `Fin n`. -/
abbrev Mat (F : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) F

namespace Mat

variable {m n : ℕ}

/-- j-th column of a matrix as a vector. -/
@[expose]
def col (A : Mat F m n) (j : Fin n) : Vec F m := fun i => A i j

/-- i-th row of a matrix as a vector. -/
@[expose]
def row (A : Mat F m n) (i : Fin m) : Vec F n := fun j => A i j

/-- Standard expansion for the `i`-th entry of `A x`. -/
@[simp] lemma mulVec_apply (A : Mat F m n) (x : Vec F n) (i : Fin m) :
    (mulVec A x) i = ∑ j : Fin n, A i j * x j := by
  simp [Matrix.mulVec, dotProduct]

end Mat

/-- Subspaces of `F^n` are Lean's `Submodule F (Fin n → F)`. -/
abbrev SubspaceVec (F : Type*) [Field F] (n : ℕ) := Submodule F (Vec F n)

namespace Mat

variable {m n : ℕ}

/-- Range (image) of a matrix as a subspace of `F^m`. -/
@[expose]
def range (A : Mat F m n) : SubspaceVec F m :=
  LinearMap.range (Matrix.mulVecLin A)

/-- Nullspace (kernel) of a matrix as a subspace of `F^n`. -/
@[expose]
def nullspace (A : Mat F m n) : SubspaceVec F n :=
  LinearMap.ker (Matrix.mulVecLin A)

lemma matrix_injective_iff_nullspace_eq_bot
    {m n : ℕ} (A : Mat F m n) :
    Function.Injective (Matrix.mulVec A) ↔
    Mat.nullspace (F := F) A = ⊥ := by
  rw [Mat.nullspace]
  exact (LinearMap.ker_eq_bot (f := Matrix.mulVecLin A)).symm

end Mat

namespace SubspaceVec

variable {m : ℕ}

/-- Given a finite-dimensional subspace, we can represent it as the range
    of a matrix `A`. -/
@[expose]
def basisMatrix (V : SubspaceVec (F := F) m) :
    Mat F m (Module.finrank F V) := by
  classical
  -- Use an explicit finite basis of `V`, indexed by `Fin (finrank F V)`.
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  exact fun i j => (b j : Vec F m) i

/-- Every subspace `V ⊆ F^m` can be written as the range of some matrix `A`. -/
lemma range_basisMatrix (V : SubspaceVec (F := F) m) :
    have A := basisMatrix (F := F) V
    V = Mat.range A := by
  classical
  dsimp only
  have hrange : Mat.range (basisMatrix V) =
      Submodule.span F (Set.range fun j => Mat.col (basisMatrix V) j) := by
    rw [Mat.range]
    exact Matrix.range_mulVecLin (basisMatrix V)
  have hcols : (fun j => Mat.col (basisMatrix V) j) =
      fun j => ((Module.finBasis F V) j : Vec F m) := by
    ext j i
    simp only [Mat.col, basisMatrix]
  rw [hrange, hcols]
  have h := congrArg (Submodule.map V.subtype) (Module.finBasis F V).span_eq
  simpa only [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp',
    Submodule.subtype_apply] using h.symm

/-- `x ∈ N(C)` iff `C x = 0`. -/
lemma mem_nullspace_iff {m k : ℕ} (C : Mat F k m) (x : Vec F m) :
    x ∈ Mat.nullspace (F := F) C ↔
    Matrix.mulVec C x = 0 := by
  rfl

end SubspaceVec

/- Direct sums -/
structure IsDirectSum
    {F : Type*} [Field F] {n : ℕ}
    (V T U : Submodule F (Fin n → F)) : Prop
where
  (sup_eq : T ⊔ U = V)
  (disjoint : T ⊓ U = ⊥ )

end LinearAlgebra
end SuccinctProofs
