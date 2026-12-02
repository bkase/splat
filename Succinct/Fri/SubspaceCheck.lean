module

public import Succinct.Checks.MatrixSparsity

public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {k n m : ℕ}

/-- A vector lies within Hamming distance `q` of the subspace. -/
@[expose]
def vectorClose (x : Vec F k) (V : Submodule F (Vec F k)) (q : ℕ) : Prop :=
  ∃ y ∈ V, weightVec (x - y) ≤ q

lemma subspace_low_weight_eq_zero (V : Submodule F (Vec F k))
    (x : Vec F k) (hx : x ∈ V)
    (hw : (weightVec x : WithTop ℕ) < subspaceDistance V) : x = 0 := by
  by_contra hn
  have hd : subspaceDistance V ≤ (weightVec x : WithTop ℕ) :=
    sInf_le ⟨x, hx, hn, rfl⟩
  exact not_lt_of_ge hd hw

/-- In the near-code regime, every passing projection decodes to the projection of `Y`.
This is Wootters's strengthening in Appendix C.1; the strict inequality matters. -/
lemma near_code_projection (X Y : Mat F k n) (G : Mat F m n)
    (V : Submodule F (Vec F k)) (q : ℕ)
    (hY : ∀ j, col Y j ∈ V)
    (hnear : ((nonZeroRows (X - Y) + q : ℕ) : WithTop ℕ) < subspaceDistance V)
    (r : Fin m) (hr : vectorClose (columnCombination X G r) V q) :
    weightVec (columnCombination (X - Y) G r) ≤ q := by
  obtain ⟨z, hz, hdist⟩ := hr
  have hw : weightVec (z - columnCombination Y G r) ≤ nonZeroRows (X - Y) + q := by
    have heq : z - columnCombination Y G r =
        columnCombination (X - Y) G r - (columnCombination X G r - z) := by
      rw [columnCombination_sub]; abel
    rw [heq]
    exact (weightVec_sub_le _ _).trans
      (Nat.add_le_add (combination_weight_le_rows _ _ _) hdist)
  have hzero := subspace_low_weight_eq_zero V (z - columnCombination Y G r)
    (V.sub_mem hz (columnCombination_mem Y G r V hY))
    ((WithTop.coe_le_coe.mpr hw).trans_lt hnear)
  have heq : z = columnCombination Y G r := sub_eq_zero.mp hzero
  simpa [columnCombination_sub, heq] using hdist

/-- General-column subspace distance check in the strict `(d' - q)` near-code regime. -/
theorem subspace_distance_check_near_code (G : Mat F m n) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (V : Submodule F (Vec F k)) (X : Mat F k n) (q : ℕ)
    (hnear : ∃ Y : Mat F k n, (∀ j, col Y j ∈ V) ∧
      ((nonZeroRows (X - Y) + q : ℕ) : WithTop ℕ) < subspaceDistance V) :
    Succinct.Prob.ProbImpEv (uniformOn (Set.univ : Set (Fin m)))
      {r | vectorClose (columnCombination X G r) V q}
      {_r | qCloseToSubspace X V q}
      ((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) := by
  obtain ⟨Y, hY, hnear⟩ := hnear
  have hs := matrix_sparsity_check G d hG hm hd (X - Y) q
  apply le_trans (measure_mono ?_) hs
  intro r hr
  refine ⟨near_code_projection X Y G V q hY hnear r hr.1, ?_⟩
  intro hrows
  exact hr.2 ⟨Y, hY, hrows⟩

/-- More than `m - d` code rows contain two independent rows. -/
lemma two_independent_rows (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (R : Finset (Fin m))
    (hR : m - d < R.card) :
    ∃ r ∈ R, ∃ s ∈ R, G r 0 * G s 1 - G r 1 * G s 0 ≠ 0 := by
  classical
  have hex : ∃ r ∈ R, G r 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact subspace_distance_contradiction G d hG R hR 1 0 (Or.inl one_ne_zero)
      (by simpa using h)
  obtain ⟨r, hr, ha⟩ := hex
  refine ⟨r, hr, ?_⟩
  by_contra h
  push Not at h
  apply subspace_distance_contradiction G d hG R hR (G r 1) (-G r 0)
    (Or.inr (neg_ne_zero.mpr ha))
  intro s hs
  have heq := h s hs
  linear_combination -heq

/-- Two independent passing projections give one common row support of size at most `2q`. -/
lemma two_projection_close (X : Mat F k 2) (G : Mat F m 2)
    (V : Submodule F (Vec F k)) (q : ℕ) (r s : Fin m)
    (hdet : G r 0 * G s 1 - G r 1 * G s 0 ≠ 0)
    (hr : vectorClose (columnCombination X G r) V q)
    (hs : vectorClose (columnCombination X G s) V q) :
    qCloseToSubspace X V (2 * q) := by
  classical
  obtain ⟨yr, hyr, her⟩ := hr
  obtain ⟨ys, hys, hes⟩ := hs
  let det := G r 0 * G s 1 - G r 1 * G s 0
  let y₀ := det⁻¹ • (G s 1 • yr - G r 1 • ys)
  let y₁ := det⁻¹ • (G r 0 • ys - G s 0 • yr)
  let Y : Mat F k 2 := fun i j => ![y₀ i, y₁ i] j
  refine ⟨Y, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact V.smul_mem _ (V.sub_mem (V.smul_mem _ hyr) (V.smul_mem _ hys))
    · exact V.smul_mem _ (V.sub_mem (V.smul_mem _ hys) (V.smul_mem _ hyr))
  · let er := columnCombination X G r - yr
    let es := columnCombination X G s - ys
    have hsupport : (Finset.univ.filter fun i => (X - Y).row i ≠ 0) ⊆
        (Finset.univ.filter fun i => er i ≠ 0) ∪
        (Finset.univ.filter fun i => es i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra h
      push Not at h
      have hr₀ : X i 0 * G r 0 + X i 1 * G r 1 = yr i := by
        have := h.1
        simpa [er, columnCombination, Mat.mulVec_apply, Fin.sum_univ_two, sub_eq_zero] using this
      have hs₀ : X i 0 * G s 0 + X i 1 * G s 1 = ys i := by
        have := h.2
        simpa [es, columnCombination, Mat.mulVec_apply, Fin.sum_univ_two, sub_eq_zero] using this
      apply hi
      funext j
      fin_cases j
      · change X i 0 - det⁻¹ * (G s 1 * yr i - G r 1 * ys i) = 0
        apply sub_eq_zero.mpr
        apply (eq_inv_mul_iff_mul_eq₀ hdet).mpr
        linear_combination G s 1 * hr₀ - G r 1 * hs₀
      · change X i 1 - det⁻¹ * (G r 0 * ys i - G s 0 * yr i) = 0
        apply sub_eq_zero.mpr
        apply (eq_inv_mul_iff_mul_eq₀ hdet).mpr
        linear_combination G r 0 * hs₀ - G s 0 * hr₀
    have hrows : nonZeroRows (X - Y) ≤ weightVec er + weightVec es := by
      simp only [nonZeroRows, weightVec, Fintype.card_subtype]
      exact (Finset.card_le_card hsupport).trans (Finset.card_union_le _ _)
    dsimp [er, es] at hrows
    omega

/-- The two-column generalized subspace distance check (§3.2.3). -/
theorem subspace_distance_check_two_col (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (V : Submodule F (Vec F k)) (X : Mat F k 2) (q : ℕ)
    (hq : ((4 * q : ℕ) : WithTop ℕ) < subspaceDistance V) :
    Succinct.Prob.ProbImpEv (uniformOn (Set.univ : Set (Fin m)))
      {r | vectorClose (columnCombination X G r) V q}
      {_r | qCloseToSubspace X V q}
      ((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) := by
  classical
  let R := Finset.univ.filter fun r => vectorClose (columnCombination X G r) V q
  by_cases hR : R.card ≤ m - d
  · have hc : R.card ≤ (q + 1) * (m - d) := by nlinarith
    apply le_trans (measure_mono Set.inter_subset_left)
    simpa [R] using uniform_fin_count_bound hm hd R (q + 1) hc
  · obtain ⟨r, hr, s, hs, hdet⟩ := two_independent_rows G d hG R (by omega)
    obtain ⟨Y, hY, hrows⟩ := two_projection_close X G V q r s hdet
      (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
    apply subspace_distance_check_near_code G d hG hm hd V X q
    refine ⟨Y, hY, ?_⟩
    exact (WithTop.coe_le_coe.mpr (show nonZeroRows (X - Y) + q ≤ 4 * q by omega)).trans_lt hq

end SuccinctProofs
