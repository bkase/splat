module

public import Succinct.Fri.SubspaceDistanceProved
public import Succinct.Prob.Implication
public import Mathlib.Probability.UniformOn

public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {k n m : ℕ}

/-- A linear combination of the columns, with coefficients from row `r` of `G`. -/
@[expose]
def columnCombination (X : Mat F k n) (G : Mat F m n) (r : Fin m) : Vec F k :=
  Matrix.mulVec X (G r)

lemma weightVec_sub_le (x y : Vec F k) :
    weightVec (x - y) ≤ weightVec x + weightVec y := by
  have hneg : weightVec (-y) = weightVec y := by
    simp [weightVec, Fintype.card_subtype]
  simpa [sub_eq_add_neg, hneg] using weightVec_triangle x (-y)

lemma weightVec_smul_le (a : F) (x : Vec F k) :
    weightVec (a • x) ≤ weightVec x := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (weightVec_smul_of_ne_zero a x ha).le

lemma columnCombination_sub (X Y : Mat F k n) (G : Mat F m n) (r : Fin m) :
    columnCombination (X - Y) G r = columnCombination X G r - columnCombination Y G r := by
  exact Matrix.sub_mulVec X Y (G r)

lemma columnCombination_mem (Y : Mat F k n) (G : Mat F m n) (r : Fin m)
    (V : Submodule F (Vec F k)) (hY : ∀ j, col Y j ∈ V) :
    columnCombination Y G r ∈ V := by
  have heq : columnCombination Y G r = ∑ j, G r j • col Y j := by
    ext i
    simp [columnCombination, Mat.mulVec_apply, col, mul_comm]
  rw [heq]
  exact V.sum_mem fun j _ => V.smul_mem _ (hY j)

lemma combination_weight_le_rows (X : Mat F k n) (G : Mat F m n) (r : Fin m) :
    weightVec (columnCombination X G r) ≤ nonZeroRows X := by
  simp only [weightVec, nonZeroRows, Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hz
  apply hi
  simp [columnCombination, Mat.mulVec_apply, show ∀ j, X i j = 0 from fun j => congr_fun hz j]

/-- The zero positions of an encoded nonzero message occupy at most `m - d` rows. -/
lemma code_zero_count_le (G : Mat F m n) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (x : Vec F n) (hx : x ≠ 0) :
    (Finset.univ.filter fun r => Matrix.mulVec G x r = 0).card ≤ m - d := by
  have hd := hG x hx
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun r => Matrix.mulVec G x r = 0)
  simp [weightVec, Fintype.card_subtype] at hd
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  simp only [Mat.mulVec_apply] at hc ⊢
  omega

/-- Matrix sparsity check, in counting form (§3.2.2). -/
theorem matrix_sparsity_count (G : Mat F m n) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (X : Mat F k n) (q : ℕ)
    (hX : q < nonZeroRows X) :
    (Finset.univ.filter fun r => weightVec (columnCombination X G r) ≤ q).card ≤
      (q + 1) * (m - d) := by
  classical
  have hcard : q + 1 ≤ (Finset.univ.filter fun i => X.row i ≠ 0).card := by
    simpa [nonZeroRows, Fintype.card_subtype] using hX
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq hcard
  let zeros (i : Fin k) := Finset.univ.filter fun r => Matrix.mulVec G (X.row i) r = 0
  have hcover : (Finset.univ.filter fun r => weightVec (columnCombination X G r) ≤ q) ⊆
      s.biUnion zeros := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_contra h
    have hn : ∀ i ∈ s, columnCombination X G r i ≠ 0 := by
      intro i hi hz
      apply h
      apply Finset.mem_biUnion.mpr
      refine ⟨i, hi, ?_⟩
      have heq : Matrix.mulVec G (X.row i) r = columnCombination X G r i := by
        simp [columnCombination, Mat.mulVec_apply, Mat.row, mul_comm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hz⟩
    have hle : s.card ≤ weightVec (columnCombination X G r) := by
      simp only [weightVec, Fintype.card_subtype]
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn i hi⟩)
    omega
  calc
    _ ≤ (s.biUnion zeros).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ s, (zeros i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, (m - d) := Finset.sum_le_sum fun i hi =>
      code_zero_count_le G d hG (X.row i) (Finset.mem_filter.mp (hs hi)).2
    _ = (q + 1) * (m - d) := by simp [hsize]

/-- Convert a finite bad-challenge count into the paper's probability bound. -/
lemma uniform_fin_count_bound {d : ℕ} (hm : 0 < m) (hd : d ≤ m)
    (s : Finset (Fin m)) (a : ℕ) (hs : s.card ≤ a * (m - d)) :
    uniformOn (Set.univ : Set (Fin m)) (s : Set (Fin m)) ≤
      (a : ℝ≥0∞) * (1 - (d : ℝ≥0∞) / m) := by
  rw [uniformOn_univ, Measure.count_apply_finset]
  have heq : (1 - (d : ℝ≥0∞) / m) = (m - d : ℕ) / (m : ℝ≥0∞) := by
    rw [ENNReal.natCast_sub m d, ENNReal.sub_div (by intros; exact_mod_cast hm.ne')]
    simp [ENNReal.div_self, hm.ne']
  rw [heq, ← mul_div_assoc, ← Nat.cast_mul, Fintype.card_fin]
  exact ENNReal.div_le_div_right (by exact_mod_cast hs : (s.card : ℝ≥0∞) ≤ ((a * (m - d) : ℕ) : ℝ≥0∞)) _

/-- Matrix sparsity check with a uniformly sampled code row (§3.2.2). -/
theorem matrix_sparsity_check (G : Mat F m n) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (X : Mat F k n) (q : ℕ) :
    Succinct.Prob.ProbImpEv (uniformOn (Set.univ : Set (Fin m)))
      {r | weightVec (columnCombination X G r) ≤ q}
      {_r | nonZeroRows X ≤ q}
      ((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) := by
  classical
  by_cases hX : nonZeroRows X ≤ q
  · simp [Succinct.Prob.ProbImpEv, hX]
  · have hc := matrix_sparsity_count G d hG X q (Nat.lt_of_not_ge hX)
    simpa [Succinct.Prob.ProbImpEv, hX] using
      uniform_fin_count_bound hm hd _ (q + 1) hc

end SuccinctProofs
