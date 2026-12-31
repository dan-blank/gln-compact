import ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.BrauerLocalParameter
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf)
def ImSurj : Prop := ∀ (x y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext x y) (w' : y.W), ∃ w, e.Im w' w
end ArtinGalois.BrauerLocalParameter
