import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.ExplicitFormulaSteps

open Filter Topology Complex MeasureTheory
open GaussianFoundations.Zeros QuaternionForms
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.OneLevel.Gamma
open QuaternionForms.Factors GaussianFoundations.Lie
open GeneralLinearForms.Converse (dec)

instance instIsClosedElemQuaternionRealS3CoeSubgroupPin : IsClosed (Spin.pin : Set S3) := Spin.isClosed_pin
instance instCompactSpaceSubtypeElemQuaternionRealS3MemSubgroupPin : CompactSpace Spin.pin := isCompact_iff_compactSpace.1 Spin.isClosed_pin.isCompact

def hp : Measure Spin.pin := Measure.haarMeasure ⊤
instance : hp.IsHaarMeasure := by unfold hp; infer_instance
instance : IsProbabilityMeasure hp := ⟨by simpa [hp] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Spin.pin))⟩
end GeneralLinearForms.OneLevel.Gamma
