import AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs
import AbelianVarieties.ThetaFunctions.Reduction.ValuativeLift
import AbelianVarieties.ThetaFunctions.Ramification.Part01

namespace Five.ValuativeLift

open CategoryTheory AlgebraicGeometry MonObj Filter ArithmeticLemmas Algebra.TensorProduct
open scoped TensorProduct
variable {M : Fld} {A : AbVar M} (C : Chart A.X.hom)

def Rep (P : A.Pts (algebraMap M Qb)) (w : C.R →ₐ[M] Qb) : Prop :=
  P.left = sp (w : C.R →+* Qb) ≫ C.ι

variable {C} {P P' : A.Pts (algebraMap M Qb)} {w w' : C.R →ₐ[M] Qb}

variable [NumberField M]

end Five.ValuativeLift
