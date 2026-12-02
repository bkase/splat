module

public import Succinct.Fri.BasisAlignment
public import Succinct.Checks.Sampling
public import Succinct.Prob.Product

public section

noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace SuccinctProofs

variable {F : Type*} [Field F] [DecidableEq F]
variable {n k m : ℕ}

/-- One step of generalized FRI distance reduction (§4.1.2).
The prover columns are fixed before the code challenge and the coordinate samples. -/
theorem basis_aligned_distance_reduction (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m) (hn : 0 < n)
    (T₀ T₁ : Mat F n k) (V : Submodule F (Vec F n)) (V' : Submodule F (Vec F k))
    (q q' q'' t : ℕ) (hq : ((4 * q : ℕ) : WithTop ℕ) < subspaceDistance V')
    (halign : BasisAligned T₀ T₁ V V' q q') (y : Vec F n) (X : Mat F k 2) :
    Succinct.Prob.ProbImpEv
      ((uniformOn (Set.univ : Set (Fin m))).prod
        (uniformOn (Set.univ : Set (Fin t → Fin n))))
      {ω | vectorClose (columnCombination X G ω.1) V' q ∧
        ∀ j, y (ω.2 j) = reconstruct T₀ T₁ X (ω.2 j)}
      {_ω | vectorClose y V (q' + q'')}
      (((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) +
        (1 - ((q'' + 1 : ℕ) : ℝ≥0∞) / n) ^ t) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs := subspace_distance_check_two_col G d hG hm hd V' X q hq
  have ht := multi_sample_sparsity_check (y - reconstruct T₀ T₁ X) q'' t
  have ht' : Succinct.Prob.ProbImpEv (uniformOn (Set.univ : Set (Fin t → Fin n)))
      {ω | ∀ j, y (ω j) = reconstruct T₀ T₁ X (ω j)}
      {_ω | weightVec (y - reconstruct T₀ T₁ X) ≤ q''}
      ((1 - ((q'' + 1 : ℕ) : ℝ≥0∞) / n) ^ t) := by
    simpa only [Pi.sub_apply, sub_eq_zero] using ht
  exact Succinct.Prob.product_checks hs ht' (fun _ _ hX hy =>
    vectorClose_triangle V y (reconstruct T₀ T₁ X) q' q'' (halign X hX) hy)

end SuccinctProofs
