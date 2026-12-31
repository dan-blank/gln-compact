import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerValuation
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem one_mem_riemannRochSpace_of_nonneg (D : C.Dv) (hD : 0 ≤ D) : (1 : C.F) ∈ B.LSp D := by
  refine Submodule.subset_span (fun W τ hτ => ?_)
  have g0 := valuation_unif_pos hτ
  rw [map_one, ← zpow_zero (W.1.valuation τ), zpow_le_zpow_iff_right_of_lt_one₀ g0 hτ.1]
  have := hD W
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

end PadicSections.G.Mv
