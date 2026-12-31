import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FixedShapes
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.TwistedPullbacks
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaSectionEvaluation

section G

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}

def y1 (S : Sf T C₁ C₂) (x : S.X) : T.M := Classical.choose (ThetaFormShape.ys S x)

def y2 (S : Sf T C₁ C₂) (x : S.X) : T.M := Classical.choose (Classical.choose_spec (ThetaFormShape.ys S x))

end G

end ThetaSectionEvaluation

end PadicSections.G.Mv
