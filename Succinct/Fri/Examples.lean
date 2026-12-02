module

public import Succinct.Fri.ReedSolomonProtocol
public import Succinct.Fri.ErrorBound
public import Mathlib.Data.ZMod.Basic

public section

namespace SuccinctProofs.FriExamples
open scoped ENNReal
noncomputable section

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17

def a : Vec F 4 := ![1, 2, 4, 8]
def b : Vec F 2 := ![1, 4]

def tailSystem : RSFriSystem F (s := 2) (Fin.append b (-b)) 0 :=
  .step (s := 1) b 0 0 32 (.terminal (fun i => b i ^ 2) 1 0)

def twoRoundSystem : RSFriSystem F (s := 4) (Fin.append a (-a)) 0 :=
  .step (s := 2) a 0 0 32 (by
      have heq : (fun i => a i ^ 2) = Fin.append b (-b) := by decide
      exact heq ▸ tailSystem)

lemma valid_cast {k s q : ℕ} {a b : Vec F k} (h : a = b)
    (P : RSFriSystem F (s := s) a q) : (h ▸ P).Valid ↔ P.Valid := by
  cases h
  rfl

lemma twoRoundSystem_valid : twoRoundSystem.Valid := by
  simp only [twoRoundSystem, RSFriSystem.Valid]
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [valid_cast]
  exact ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩

lemma error_cast {k s q : ℕ} {a b : Vec F k} (h : a = b)
    (P : RSFriSystem F (s := s) a q) :
    FriSystem.error 17 16 (h ▸ P).toFriSystem = FriSystem.error 17 16 P.toFriSystem := by
  cases h
  rfl

theorem two_round_error_lt_one : FriSystem.error 17 16 twoRoundSystem.toFriSystem < 1 := by
  simp only [twoRoundSystem, RSFriSystem.toFriSystem, FriSystem.error]
  rw [error_cast]
  norm_num only [tailSystem, RSFriSystem.toFriSystem, FriSystem.error]
  have hcode : (1 - 16 / 17 : ℝ≥0∞) = 1 / 17 := by
    have h := friFieldGenerator_error F
    norm_num [F] at h
    simpa using h
  rw [hcode]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_sub_of_le, ENNReal.toReal_pow, ENNReal.toReal_div]


example (strategy : FriSystem.Strategy 17 twoRoundSystem.toFriSystem) (y : Vec F 8) :
    Succinct.Prob.ProbImpEv (FriSystem.randomness 17 twoRoundSystem.toFriSystem)
      {ω | FriSystem.Accept (friFieldGenerator F) twoRoundSystem.toFriSystem strategy y ω}
      {_ω | vectorClose y (rsSpace (Fin.append a (-a)) 4) 0}
      (FriSystem.error 17 16 twoRoundSystem.toFriSystem) := by
  exact FriSystem.generalized_fri_soundness _ 16 (friFieldGenerator_distance F)
    (by decide) (by decide) _ (RSFriSystem.valid _ twoRoundSystem_valid) _ _

example (y : Vec F 8) (hy : y ∈ rsSpace (Fin.append a (-a)) 4) :
    ∃ strategy : FriSystem.Strategy 17 twoRoundSystem.toFriSystem,
      ∀ ω, FriSystem.Accept (friFieldGenerator F) twoRoundSystem.toFriSystem strategy y ω :=
  RSFriSystem.fri_rs_completeness _ _ _ hy


end

end SuccinctProofs.FriExamples
