import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Classical
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂ {L : Type} [Field L] {R : ValuationSubring L} {f : L} : R.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ R := by
  rw [← R.mem_nonunits_iff, R.mem_nonunits_iff_or]
theorem valuation_map_lt_one_iff_of_kp {L : Type} [Field L] {R : ValuationSubring L} {s : RingAut L} (h : PreservesValuationSubring₃ s R) {f : L} : R.valuation (s f) < 1 ↔ R.valuation f < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂, valuation_lt_one_iff_eq_zero_or_inv_notMem₂, ← map_inv₀, h, map_eq_zero]
end ProPGrothendieck.SurfaceActionWeightCriterion
