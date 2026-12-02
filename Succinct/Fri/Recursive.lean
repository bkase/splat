module

public import Succinct.Fri.DistanceReduction

public section

noncomputable section
open scoped ENNReal
open MeasureTheory ProbabilityTheory

namespace SuccinctProofs

universe u

variable {F : Type u} [Field F] [DecidableEq F]

/-- A finite chain of basis-aligned proximity reductions, ending with a direct subspace check. -/
inductive FriSystem (F : Type u) [Field F] [DecidableEq F] :
    (n : ℕ) → Submodule F (Vec F n) → ℕ → Type _ where
  | terminal (n : ℕ) (V : Submodule F (Vec F n)) (q : ℕ) : FriSystem F n V q
  | step {n k : ℕ} (V : Submodule F (Vec F n)) (V' : Submodule F (Vec F k))
      (q₀ q t : ℕ) (T₀ T₁ : Mat F n k)
      (next : FriSystem F k V' q) : FriSystem F n V q₀

namespace FriSystem

variable {n q₀ : ℕ} {V : Submodule F (Vec F n)}

/-- Distance, basis-alignment and threshold hypotheses at every level. -/
@[expose]
def Valid : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Prop
  | _, _, _, .terminal .. => True
  | n, V, _, .step _ V' q₀ q _ T₀ T₁ next =>
      0 < n ∧ ((4 * q : ℕ) : WithTop ℕ) < subspaceDistance V' ∧
      BasisAligned T₀ T₁ V V' q (2 * q) ∧ 3 * q ≤ q₀ ∧ Valid next

/-- Fresh code-row and coordinate challenges for each round. -/
@[expose]
def Challenges (m : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Type
  | _, _, _, .terminal .. => Unit
  | n, _, _, .step _ _ _ _ t _ _ next =>
      (Fin m × (Fin t → Fin n)) × Challenges m next

instance challengesFintype (m : ℕ) (P : FriSystem F n V q₀) : Fintype (Challenges m P) := by
  induction P with
  | terminal => exact inferInstanceAs (Fintype Unit)
  | step _ _ _ _ t _ _ next ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((_ × _) × Challenges m next))

instance challengesMeasurableSpace (m : ℕ) (P : FriSystem F n V q₀) :
    MeasurableSpace (Challenges m P) := by
  induction P with
  | terminal => exact inferInstanceAs (MeasurableSpace Unit)
  | step _ _ _ _ t _ _ next ih =>
    letI := ih
    exact inferInstanceAs (MeasurableSpace ((_ × _) × Challenges m next))

instance challengesMeasurableSingleton (m : ℕ) (P : FriSystem F n V q₀) :
    MeasurableSingletonClass (Challenges m P) := by
  induction P with
  | terminal => exact inferInstanceAs (MeasurableSingletonClass Unit)
  | step _ _ _ _ t _ _ next ih =>
    have := ih
    exact inferInstanceAs (MeasurableSingletonClass ((_ × _) × Challenges m next))

/-- A prover chooses its columns before the current challenges.
Every continuation can depend on all the code-row and sample challenges seen so far. -/
@[expose]
def Strategy (m : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Type u
  | _, _, _, .terminal .. => PUnit.{u + 1}
  | _, _, _, @FriSystem.step _ _ _ n k _ _ _ _ t _ _ next =>
      Mat F k 2 × ((Fin m × (Fin t → Fin n)) → Strategy m next)

/-- The independent challenge distribution, with one pair of fresh challenges per round. -/
@[expose]
def randomness (m : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    (P : FriSystem F n V q) → Measure (Challenges m P)
  | _, _, _, .terminal .. => Measure.dirac ()
  | n, _, _, .step _ _ _ _ t _ _ next =>
      ((uniformOn (Set.univ : Set (Fin m))).prod
        (uniformOn (Set.univ : Set (Fin t → Fin n)))).prod (randomness m next)

theorem randomness_probability (m : ℕ) (hm : 0 < m) (P : FriSystem F n V q₀)
    (hvalid : Valid P) : IsProbabilityMeasure (randomness m P) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  induction P with
  | terminal => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | @step n _ _ _ _ _ _ _ _ next ih =>
    have : Nonempty (Fin n) := ⟨⟨0, hvalid.1⟩⟩
    have := ih hvalid.2.2.2.2
    exact inferInstanceAs (IsProbabilityMeasure ((_ : Measure _).prod (randomness m next)))

/-- The verifier checks sampled reconstruction equalities, folds, and finally checks membership. -/
@[expose]
def Accept {m : ℕ} (G : Mat F m 2) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    (P : FriSystem F n V q) → Strategy m P → Vec F n → Challenges m P → Prop
  | _, V, _, .terminal .., _, y, _ => y ∈ V
  | _, _, _, .step _ _ _ _ _ T₀ T₁ next, strategy, y, ω =>
      (∀ j, y (ω.1.2 j) = reconstruct T₀ T₁ strategy.1 (ω.1.2 j)) ∧
      Accept G next (strategy.2 ω.1) (columnCombination strategy.1 G ω.1.1) ω.2

/-- The sum of the subspace and sampling errors over the full chain. -/
@[expose]
def error (m d : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → ℝ≥0∞
  | _, _, _, .terminal .. => 0
  | n, _, _, .step _ _ _ q t _ _ next =>
      (((q + 1 : ℕ) : ℝ≥0∞) * (1 - (d : ℝ≥0∞) / m) +
        (1 - ((q + 1 : ℕ) : ℝ≥0∞) / n) ^ t) + error m d next

/-- Per-round `(current length, folded tolerance, number of samples)` parameters. -/
@[expose]
def parameters : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → List (ℕ × ℕ × ℕ)
  | _, _, _, .terminal .. => []
  | n, _, _, .step _ _ _ q t _ _ next => (n, q, t) :: parameters next

lemma error_eq_parameter_sum (m d : ℕ) (P : FriSystem F n V q₀) :
    error m d P = ((parameters P).map (fun a =>
      (((a.2.1 + 1 : ℕ) : ℝ≥0∞) * (1 - (d : ℝ≥0∞) / m)) +
        (1 - ((a.2.1 + 1 : ℕ) : ℝ≥0∞) / a.1) ^ a.2.2)).sum := by
  induction P with
  | terminal => rfl
  | step _ _ _ _ _ _ _ next ih => simp only [error, parameters, List.map_cons, List.sum_cons, ih]

/-- End-to-end soundness of adaptive, recursive generalized FRI (§4.2). -/
theorem generalized_fri_soundness {m : ℕ} (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (P : FriSystem F n V q₀) (hvalid : Valid P) (strategy : Strategy m P) (y : Vec F n) :
    Succinct.Prob.ProbImpEv (randomness m P) {ω | Accept G P strategy y ω}
      {_ω | vectorClose y V q₀} (error m d P) := by
  induction P with
  | terminal n V q =>
    by_cases hy : y ∈ V
    · have hc : vectorClose y V q := ⟨y, hy, by simp⟩
      simp [Succinct.Prob.ProbImpEv, hc]
    · simp [Succinct.Prob.ProbImpEv, Accept, hy]
  | @step n k V V' q₀ q t T₀ T₁ next ih =>
    obtain ⟨hn, hq, halign, hthreshold, hnext⟩ := hvalid
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have := randomness_probability m hm next hnext
    have hstep := basis_aligned_distance_reduction G d hG hm hd hn T₀ T₁ V V'
      q (2 * q) q t hq halign y strategy.1
    have hstep' : Succinct.Prob.ProbImpEv
        ((uniformOn (Set.univ : Set (Fin m))).prod
          (uniformOn (Set.univ : Set (Fin t → Fin n))))
        {a | (∀ j, y (a.2 j) = reconstruct T₀ T₁ strategy.1 (a.2 j)) ∧
          vectorClose (columnCombination strategy.1 G a.1) V' q}
        {_a | vectorClose y V q₀}
        ((((q + 1 : ℕ) : ℝ≥0∞) * (1 - (d : ℝ≥0∞) / m)) +
          (1 - ((q + 1 : ℕ) : ℝ≥0∞) / n) ^ t) := by
      apply le_trans (measure_mono ?_) hstep
      intro a ha
      refine ⟨⟨ha.1.2, ha.1.1⟩, ?_⟩
      rintro ⟨z, hz, hdist⟩
      exact ha.2 ⟨z, hz, hdist.trans (by omega)⟩
    exact Succinct.Prob.adaptive_compose _ _ _ _ _ _ hstep'
      (fun a => ih hnext (strategy.2 a) (columnCombination strategy.1 G a.1))

/-- Every codeword at every level has a two-column decomposition in the next subspace. -/
@[expose]
def Splits : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Prop
  | _, _, _, .terminal .. => True
  | _, V, _, .step _ V' _ _ _ T₀ T₁ next =>
      (∀ y ∈ V, ∃ X, (∀ j, col X j ∈ V') ∧ reconstruct T₀ T₁ X = y) ∧ Splits next

/-- An honest prover passes every check, for every sequence of challenges. -/
theorem completeness {m : ℕ} (G : Mat F m 2) (P : FriSystem F n V q₀)
    (hsplit : Splits P) (y : Vec F n) (hy : y ∈ V) :
    ∃ strategy : Strategy m P, ∀ ω, Accept G P strategy y ω := by
  induction P with
  | terminal => exact ⟨PUnit.unit, fun _ => hy⟩
  | @step n k V V' q₀ q t T₀ T₁ next ih =>
    obtain ⟨X, hX, heq⟩ := hsplit.1 y hy
    have hnext : ∀ a : Fin m × (Fin t → Fin n),
        ∃ s : Strategy m next, ∀ ω, Accept G next s (columnCombination X G a.1) ω := by
      intro a
      exact ih hsplit.2 _ (columnCombination_mem X G a.1 V' hX)
    choose strategies hstrategies using hnext
    refine ⟨⟨X, strategies⟩, ?_⟩
    intro ⟨a, ω⟩
    exact ⟨fun j => congr_fun heq.symm (a.2 j), hstrategies a ω⟩

end FriSystem
end SuccinctProofs
