import AbelianVarieties.EffectiveTheta.Forms.Parts
import AbelianVarieties.ThetaFunctions.Assembly.Algebraic

namespace ThetaBound

open Matrix AbelianVarietyPoints ThetaUniformization.UniformizationLemmas CategoryTheory

variable {K : Fld} {A B : AbVar K} {e : Qb →+* ℂ} {g g' : ℕ}

abbrev IsAlgebraicMap (φ : Geo A →+ Geo B) : Prop := ThetaGeometricPoints.IsAlg (A := cv A) (B := cv B) φ

end ThetaBound
