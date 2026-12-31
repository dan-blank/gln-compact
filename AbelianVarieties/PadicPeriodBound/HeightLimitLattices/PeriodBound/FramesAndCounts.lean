import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.JetsAtTorsionPoints
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.UltraproductIsomorphisms
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.TransvectionProducts

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices.Sc
open AbcFoundations HCone MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {g : ℕ}

theorem ev_poly {l : ℕ} (hl : 2 ≤ l) (A : ℝ) (k : ℕ) : ∀ᶠ i : ℕ in atTop, A * (i : ℝ) ^ k ≤ (l : ℝ) ^ i := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl
  have := (tendsto_pow_const_div_const_pow_of_one_lt k h1).const_mul A
  rw [mul_zero] at this
  filter_upwards [this.eventually_le_const zero_lt_one] with i hi
  rwa [← mul_div_assoc, div_le_one (by positivity)] at hi

end HeightLimitLattices.Sc
