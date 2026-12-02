module

public import Mathlib.Tactic
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Notation

set_option warningAsError false

public section

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SPLAT

universe u
variable {F : Type u} [Field F] [DecidableEq F]
variable {k n m s q₀ : ℕ}

abbrev Vec (F : Type*) (n : ℕ) := Fin n → F
abbrev Mat (F : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) F

@[expose]
def weightVec (x : Vec F k) : ℕ := Fintype.card {i : Fin k | x i ≠ 0}

@[expose]
def ProbImpEv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : Set Ω) (p : ℝ≥0∞) : Prop := μ (A ∩ Bᶜ) ≤ p

@[expose]
def subspaceDistance (V : Submodule F (Vec F k)) : WithTop ℕ :=
  sInf { w : WithTop ℕ | ∃ x : Vec F k, x ∈ V ∧ x ≠ 0 ∧ w = weightVec x }


@[expose]
def nonZeroRows (X : Mat F k n) : ℕ :=
  Fintype.card { i : Fin k | X.row i ≠ 0 }

@[expose]
def col (A : Mat F k n) (j : Fin n) : Vec F k :=
  fun i => A i j

@[expose]
def qCloseToSubspace (X : Mat F k n) (V : Submodule F (Vec F k)) (q : ℕ) : Prop :=
  ∃ Y : Mat F k n,
    (∀ j : Fin n, col Y j ∈ V) ∧
    (nonZeroRows (X - Y) ≤ q)

@[expose]
def codeHasDistanceAtLeast (G : Mat F m n) (d : ℕ) : Prop :=
  ∀ x : Vec F n, x ≠ 0 → weightVec (Matrix.mulVec G x) ≥ d

@[expose]
def columnCombination (X : Mat F k n) (G : Mat F m n) (r : Fin m) : Vec F k :=
  Matrix.mulVec X (G r)

@[expose]
def vectorClose (x : Vec F k) (V : Submodule F (Vec F k)) (q : ℕ) : Prop :=
  ∃ y ∈ V, weightVec (x - y) ≤ q

@[expose]
def reconstruct (T₀ T₁ : Mat F n k) (X : Mat F k 2) : Vec F n :=
  Matrix.mulVec T₀ (col X 0) + Matrix.mulVec T₁ (col X 1)

@[expose]
def BasisAligned (T₀ T₁ : Mat F n k)
    (V : Submodule F (Vec F n)) (V' : Submodule F (Vec F k)) (q q' : ℕ) : Prop :=
  ∀ X : Mat F k 2, qCloseToSubspace X V' q → vectorClose (reconstruct T₀ T₁ X) V q'

@[expose]
def halvingT₀ (k : ℕ) : Mat F (k + k) k :=
  fun i j => Fin.append (fun r => if r = j then 1 else 0)
    (fun r => if r = j then 1 else 0) i

@[expose]
def halvingT₁ (a : Vec F k) : Mat F (k + k) k :=
  fun i j => Fin.append (fun r => if r = j then a r else 0)
    (fun r => if r = j then -a r else 0) i

inductive FriSystem (F : Type u) [Field F] [DecidableEq F] :
    (n : ℕ) → Submodule F (Vec F n) → ℕ → Type _ where
  | terminal (n : ℕ) (V : Submodule F (Vec F n)) (q : ℕ) : FriSystem F n V q
  | step {n k : ℕ} (V : Submodule F (Vec F n)) (V' : Submodule F (Vec F k))
      (q₀ q t : ℕ) (T₀ T₁ : Mat F n k)
      (next : FriSystem F k V' q) : FriSystem F n V q₀

namespace FriSystem

variable {V : Submodule F (Vec F n)}

@[expose]
def Valid : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Prop
  | _, _, _, .terminal .. => True
  | n, V, _, .step _ V' q₀ q _ T₀ T₁ next =>
      0 < n ∧ ((4 * q : ℕ) : WithTop ℕ) < subspaceDistance V' ∧
      BasisAligned T₀ T₁ V V' q (2 * q) ∧ 3 * q ≤ q₀ ∧ Valid next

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

@[expose]
def Strategy (m : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Type u
  | _, _, _, .terminal .. => PUnit.{u + 1}
  | _, _, _, @FriSystem.step _ _ _ n k _ _ _ _ t _ _ next =>
      Mat F k 2 × ((Fin m × (Fin t → Fin n)) → Strategy m next)

@[expose]
def randomness (m : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    (P : FriSystem F n V q) → Measure (Challenges m P)
  | _, _, _, .terminal .. => Measure.dirac ()
  | n, _, _, .step _ _ _ _ t _ _ next =>
      ((uniformOn (Set.univ : Set (Fin m))).prod
        (uniformOn (Set.univ : Set (Fin t → Fin n)))).prod (randomness m next)

@[expose]
def Accept {m : ℕ} (G : Mat F m 2) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    (P : FriSystem F n V q) → Strategy m P → Vec F n → Challenges m P → Prop
  | _, V, _, .terminal .., _, y, _ => y ∈ V
  | _, _, _, .step _ _ _ _ _ T₀ T₁ next, strategy, y, ω =>
      (∀ j, y (ω.1.2 j) = reconstruct T₀ T₁ strategy.1 (ω.1.2 j)) ∧
      Accept G next (strategy.2 ω.1) (columnCombination strategy.1 G ω.1.1) ω.2

@[expose]
def error (m d : ℕ) : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → ℝ≥0∞
  | _, _, _, .terminal .. => 0
  | n, _, _, .step _ _ _ q t _ _ next =>
      (((q + 1 : ℕ) : ℝ≥0∞) * (1 - (d : ℝ≥0∞) / m) +
        (1 - ((q + 1 : ℕ) : ℝ≥0∞) / n) ^ t) + error m d next

@[expose]
def parameters : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → List (ℕ × ℕ × ℕ)
  | _, _, _, .terminal .. => []
  | n, _, _, .step _ _ _ q t _ _ next => (n, q, t) :: parameters next

@[expose]
def Splits : {n : ℕ} → {V : Submodule F (Vec F n)} → {q : ℕ} →
    FriSystem F n V q → Prop
  | _, _, _, .terminal .. => True
  | _, V, _, .step _ V' _ _ _ T₀ T₁ next =>
      (∀ y ∈ V, ∃ X, (∀ j, col X j ∈ V') ∧ reconstruct T₀ T₁ X = y) ∧ Splits next

end FriSystem

@[expose]
def reedSolomonEval (points : Fin k → F) (coeffs : Fin s → F) : Vec F k :=
  fun i => ∑ j : Fin s, coeffs j * points i ^ j.val

@[expose]
def friFieldGenerator (F : Type*) [Field F] [DecidableEq F] [Fintype F] :
    Mat F (Fintype.card F) 2 := fun r => ![1, (Fintype.equivFin F).symm r]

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

inductive RSFriSystem (F : Type*) [Field F] [DecidableEq F] :
    {k s : ℕ} → Vec F k → ℕ → Type _ where
  | terminal {k : ℕ} (a : Vec F k) (s q : ℕ) : RSFriSystem F (s := s) a q
  | step {k s : ℕ} (a : Vec F k) (q₀ q t : ℕ)
      (next : RSFriSystem F (s := s) (fun i => a i ^ 2) q) :
      RSFriSystem F (s := 2 * s) (Fin.append a (-a)) q₀

namespace RSFriSystem

variable {a : Vec F k}

@[expose]
def Valid : {k s : ℕ} → {a : Vec F k} → {q : ℕ} → RSFriSystem F (s := s) a q → Prop
  | _, _, _, _, .terminal .. => True
  | _, _, _, _, @RSFriSystem.step _ _ _ k s a q₀ q _ next =>
      0 < s ∧ s ≤ k ∧ Function.Injective (fun i => a i ^ 2) ∧
        4 * q < k - s + 1 ∧ 3 * q ≤ q₀ ∧ Valid next

@[expose]
def toFriSystem : {k s : ℕ} → {a : Vec F k} → {q : ℕ} →
    RSFriSystem F (s := s) a q → FriSystem F k (rsSpace a s) q
  | k, s, a, q, .terminal .. => .terminal k (rsSpace a s) q
  | _, _, _, _, .step a q₀ q t next =>
      .step _ _ q₀ q t (halvingT₀ _) (halvingT₁ a) (toFriSystem next)

end RSFriSystem

/-- Two-column generalized subspace distance check (§3.2.3), for arbitrary linear challenge codes. -/
theorem subspace_distance_check_two_col (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (V : Submodule F (Vec F k)) (X : Mat F k 2) (q : ℕ)
    (hq : ((4 * q : ℕ) : WithTop ℕ) < subspaceDistance V) :
    ProbImpEv (uniformOn (Set.univ : Set (Fin m)))
      {r | vectorClose (columnCombination X G r) V q}
      {_r | qCloseToSubspace X V q}
      ((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) := by
  sorry

/-- General-column subspace distance check in the strict near-code regime (Appendix C.1). -/
theorem subspace_distance_check_near_code (G : Mat F m n) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (V : Submodule F (Vec F k)) (X : Mat F k n) (q : ℕ)
    (hnear : ∃ Y : Mat F k n, (∀ j, col Y j ∈ V) ∧
      ((nonZeroRows (X - Y) + q : ℕ) : WithTop ℕ) < subspaceDistance V) :
    ProbImpEv (uniformOn (Set.univ : Set (Fin m)))
      {r | vectorClose (columnCombination X G r) V q}
      {_r | qCloseToSubspace X V q}
      ((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) := by
  sorry

/-- Basis-aligned one-step distance reduction with independent coordinate samples (§4.1.2). -/
theorem basis_aligned_distance_reduction (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m) (hn : 0 < n)
    (T₀ T₁ : Mat F n k) (V : Submodule F (Vec F n)) (V' : Submodule F (Vec F k))
    (q q' q'' t : ℕ) (hq : ((4 * q : ℕ) : WithTop ℕ) < subspaceDistance V')
    (halign : BasisAligned T₀ T₁ V V' q q') (y : Vec F n) (X : Mat F k 2) :
    ProbImpEv
      ((uniformOn (Set.univ : Set (Fin m))).prod
        (uniformOn (Set.univ : Set (Fin t → Fin n))))
      {ω | vectorClose (columnCombination X G ω.1) V' q ∧
        ∀ j, y (ω.2 j) = reconstruct T₀ T₁ X (ω.2 j)}
      {_ω | vectorClose y V (q' + q'')}
      (((q + 1 : ℕ) * (1 - (d : ℝ≥0∞) / m)) +
        (1 - ((q'' + 1 : ℕ) : ℝ≥0∞) / n) ^ t) := by
  sorry

/-- Adaptive recursive generalized FRI soundness (§4.2), with summed and geometric-schedule bounds.
`Q` is the first folded tolerance and `N` the initial length; round indices start at zero. -/
theorem generalized_fri_soundness (G : Mat F m 2) (d : ℕ)
    (hG : codeHasDistanceAtLeast G d) (hm : 0 < m) (hd : d ≤ m)
    (V : Submodule F (Vec F n)) (P : FriSystem F n V q₀) (hvalid : FriSystem.Valid P)
    (strategy : FriSystem.Strategy m P) (y : Vec F n) :
    ProbImpEv (FriSystem.randomness m P) {ω | FriSystem.Accept G P strategy y ω}
      {_ω | vectorClose y V q₀} (FriSystem.error m d P) ∧
    ∀ (Q N η : ℝ), 0 ≤ Q → 0 < N → 0 ≤ η →
      (∀ i : Fin (FriSystem.parameters P).length, ((FriSystem.parameters P).get i).1 > 0) →
      (∀ i : Fin (FriSystem.parameters P).length,
        (((FriSystem.parameters P).get i).1 : ℝ) = N / 2 ^ i.val) →
      (∀ i : Fin (FriSystem.parameters P).length,
        (((FriSystem.parameters P).get i).2.1 : ℝ) ≤ Q / 3 ^ i.val) →
      (∀ i : Fin (FriSystem.parameters P).length,
        Q / 3 ^ i.val ≤ (((FriSystem.parameters P).get i).2.1 + 1 : ℕ)) →
      (∀ i : Fin (FriSystem.parameters P).length,
        η * (3 / 2 : ℝ) ^ i.val ≤ ((FriSystem.parameters P).get i).2.2) →
      ProbImpEv (FriSystem.randomness m P) {ω | FriSystem.Accept G P strategy y ω}
        {_ω | vectorClose y V q₀}
        (ENNReal.ofReal (((3 / 2 : ℝ) * Q + (FriSystem.parameters P).length) * (1 - (d : ℝ) / m) +
          (FriSystem.parameters P).length * Real.exp (-η * Q / N))) := by
  sorry

/-- Recursive Reed-Solomon completeness and soundness on repeated-squaring paired domains (§4.2).
The challenge code consists of all rows `(1, α)` and has error factor `1 / |F|`. -/
theorem fri_rs_correctness [Fintype F] (a : Vec F k)
    (P : RSFriSystem F (s := s) a q₀) (hvalid : RSFriSystem.Valid P) :
    (∀ y ∈ rsSpace a s, ∃ strategy : FriSystem.Strategy (Fintype.card F) P.toFriSystem,
      ∀ ω, FriSystem.Accept (friFieldGenerator F) P.toFriSystem strategy y ω) ∧
    (∀ (strategy : FriSystem.Strategy (Fintype.card F) P.toFriSystem) (y : Vec F k),
      ProbImpEv (FriSystem.randomness (Fintype.card F) P.toFriSystem)
        {ω | FriSystem.Accept (friFieldGenerator F) P.toFriSystem strategy y ω}
        {_ω | vectorClose y (rsSpace a s) q₀}
        ((FriSystem.parameters P.toFriSystem).map (fun b =>
          ((b.2.1 + 1 : ℕ) : ℝ≥0∞) / Fintype.card F +
            (1 - ((b.2.1 + 1 : ℕ) : ℝ≥0∞) / b.1) ^ b.2.2)).sum) := by
  sorry

end SPLAT
