import GaussianModel.QuaternionForms.Plane.Defs.Translates

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Metric
variable {E : Type} [VField E] [HasLimits E] {ι : Type} [Fintype ι]

def Plane.push (P : Plane E) (a : ℂ → E) (x : Spot E) : E := directIntegralInMeasure (P.pos x) a

end QuaternionForms
