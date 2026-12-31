import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.IntegralDenominator
noncomputable section
open Classical
namespace PadicSections.G.ValuationTransferRegular
open PadicSections.B

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]

theorem val_const (V : HPlace k F) {c : k} (hc : c ≠ 0) : V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : 0 < V.1.valuation (algebraMap k F c) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc))
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

end PadicSections.G.ValuationTransferRegular
