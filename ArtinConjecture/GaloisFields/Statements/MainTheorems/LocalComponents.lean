import Mathlib
import ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
import ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLanglandsHypotheses
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TopN3
open ArtinGalois.TopN ArtinGalois.TopN2
def NLocEx2 : Prop := X2 → ArtinGalois.LocalGlobalInputs.Lent2 → LocExists
def NSatRec2 : Prop := X2 → ArtinGalois.LocalGlobalInputs.Lent2 → SatRec
end ArtinGalois.TopN3
