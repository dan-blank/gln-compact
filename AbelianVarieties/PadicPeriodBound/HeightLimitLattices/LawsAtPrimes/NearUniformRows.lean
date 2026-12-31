import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.LimitLaws
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.NearUniformTestFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem small {j} (P : S.Pm j) {M : ℕ} (h : S.P₀ j ^ 2 ≤ M) : (2 * P.1.1 / M : ℝ) ≤ 4 / S.P₀ j := by
  have a : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  have b : (P.1.1 : ℝ) ≤ 2 * S.P₀ j := by exact_mod_cast (S.MemDyadicInterval j P.1 P.2).2
  have c : (S.P₀ j : ℝ) ^ 2 ≤ M := by exact_mod_cast h
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith
instance {j} (P : S.Pm j) : Fact P.1.1.Prime := ⟨P.1.2⟩
end Ba
end HeightLimitLattices
