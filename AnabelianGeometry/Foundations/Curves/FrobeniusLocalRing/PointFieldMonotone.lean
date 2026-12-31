import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PointFieldComparison

theorem le_pointField₃ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) : L ≤ C.ptF L V := by
  intro a ha
  exact IntermediateField.subset_adjoin K _ (Or.inl ha)

end PointFieldComparison

end PadicSections.G.Mv
