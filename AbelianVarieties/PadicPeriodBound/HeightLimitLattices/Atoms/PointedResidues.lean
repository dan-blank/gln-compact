import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Statement
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.NearUniformCarries
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem one_le_logScale₂ (j) : 1 ≤ S.LevelLogScale j := by
  have : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  rw [Setup.LevelLogScale, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
theorem N_le : ∃ c : ℕ, ∀ j, S.N j ≤ S.P₀ j ^ c :=
  S.N_le.imp fun _ h j => Nat.le_of_dvd (pow_pos (by have := S.P₀_ge j; omega) _) (h j).2
abbrev β (S : Setup R Kd) (j : ℕ) : ℕ := S.N j * S.P₀ j
instance (i : S.reg.PrimePointIndex) : Fact (i.2.1.1.1).Prime := ⟨i.2.1.1.2⟩
instance (j) : Nonempty (S.Ω j) := ⟨0, fun c => ⟨0, by have := (S.M_ge j c.1).1; have := S.P₀_ge j; nlinarith⟩⟩
variable {Z : Zero A S.reg} {B : Bar Z}
end At
end HeightLimitLattices
