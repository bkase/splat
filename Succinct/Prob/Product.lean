module

public import Succinct.Prob.Implication
public import Mathlib.MeasureTheory.Measure.Prod

public section

open MeasureTheory
open scoped ENNReal

namespace Succinct.Prob

/-- Combine checks on independent challenges, then apply a deterministic implication. -/
lemma product_checks {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B : Set Ω} {A' B' : Set Ω'} {C : Set (Ω × Ω')} {p p' : ℝ≥0∞}
    (h : ProbImpEv μ A B p) (h' : ProbImpEv ν A' B' p')
    (hC : ∀ a b, a ∈ B → b ∈ B' → (a, b) ∈ C) :
    ProbImpEv (μ.prod ν) (A ×ˢ A') C (p + p') := by
  have hsub : (A ×ˢ A') ∩ Cᶜ ⊆
      ((A ∩ Bᶜ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (A' ∩ B'ᶜ)) := by
    intro ⟨a, b⟩ hab
    by_cases ha : a ∈ B
    · exact Or.inr ⟨Set.mem_univ _, hab.1.2, fun hb => hab.2 (hC a b ha hb)⟩
    · exact Or.inl ⟨⟨hab.1.1, ha⟩, Set.mem_univ _⟩
  calc
    (μ.prod ν) ((A ×ˢ A') ∩ Cᶜ) ≤
        (μ.prod ν) (((A ∩ Bᶜ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (A' ∩ B'ᶜ))) :=
      measure_mono hsub
    _ ≤ (μ.prod ν) ((A ∩ Bᶜ) ×ˢ Set.univ) +
        (μ.prod ν) (Set.univ ×ˢ (A' ∩ B'ᶜ)) := measure_union_le _ _
    _ = μ (A ∩ Bᶜ) + ν (A' ∩ B'ᶜ) := by simp only [Measure.prod_prod, measure_univ, mul_one, one_mul]
    _ ≤ p + p' := add_le_add h h'

/-- Compose a reduction with a continuation that can depend on every earlier challenge.
The continuation bound holds separately for each fixed first-round transcript. -/
lemma adaptive_compose {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [Fintype Ω] [Fintype Γ] [MeasurableSingletonClass Ω] [MeasurableSingletonClass Γ]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (check B : Ω → Prop) (tail : Ω → Γ → Prop) (Q : Prop) (p p' : ℝ≥0∞)
    (hstep : ProbImpEv μ {a | check a ∧ B a} {_a | Q} p)
    (htail : ∀ a, ProbImpEv ν {b | tail a b} {_b | B a} p') :
    ProbImpEv (μ.prod ν) {ab | check ab.1 ∧ tail ab.1 ab.2} {_ab | Q} (p + p') := by
  classical
  let E : Set Ω := {a | (check a ∧ B a) ∧ ¬Q}
  let D : Set (Ω × Γ) := {ab | tail ab.1 ab.2 ∧ ¬B ab.1}
  have hsub : {ab : Ω × Γ | check ab.1 ∧ tail ab.1 ab.2} ∩ {ab | Q}ᶜ ⊆
      (E ×ˢ Set.univ) ∪ D := by
    intro ⟨a, b⟩ hab
    by_cases hB : B a
    · exact Or.inl ⟨⟨⟨hab.1.1, hB⟩, hab.2⟩, Set.mem_univ _⟩
    · exact Or.inr ⟨hab.1.2, hB⟩
  have hD : (μ.prod ν) D ≤ p' := by
    rw [Measure.prod_apply (Set.toFinite D).measurableSet]
    calc
      _ ≤ ∫⁻ _a, p' ∂μ := lintegral_mono fun a => htail a
      _ = p' := by simp
  calc
    _ ≤ (μ.prod ν) ((E ×ˢ Set.univ) ∪ D) := measure_mono hsub
    _ ≤ (μ.prod ν) (E ×ˢ Set.univ) + (μ.prod ν) D := measure_union_le _ _
    _ ≤ p + p' := by
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact add_le_add hstep hD

end Succinct.Prob
