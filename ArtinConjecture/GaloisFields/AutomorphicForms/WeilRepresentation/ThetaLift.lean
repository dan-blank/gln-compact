import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.SiegelSets
import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.GlobalWeilTheta
open Matrix MeasureTheory NumberField IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ}

variable {D : Datum Kp (Fin N)}

section Lift
attribute [local instance] ArtinGalois.UGrpF.topA
local instance measurableSpace_adelic_group : MeasurableSpace (UnitaryAdelicPoints₂ D) := @borel _ (ArtinGalois.UGrpF.topA D)

end Lift

end ArtinGalois.GlobalWeilTheta
