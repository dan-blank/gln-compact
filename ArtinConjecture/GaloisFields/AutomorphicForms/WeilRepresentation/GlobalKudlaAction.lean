import ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.ThetaLift
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.GlobalKudlaAction
open Matrix MeasureTheory NumberField IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction ArtinGalois.GlobalWeilTheta
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp]

section Four
local instance measurableSpace_adelic_vector (m : ℕ) : MeasurableSpace (Fin m → A Kp) := borel _

end Four

@[reducible] def borelQuadAdelic (d : Kp) (M : ℕ) : MeasurableSpace (Fin M → AKd d) := borel _

end ArtinGalois.GlobalKudlaAction
