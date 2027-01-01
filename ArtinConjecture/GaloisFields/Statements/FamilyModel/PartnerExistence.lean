import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false

namespace ArtinGalois.J5

def PartnerB2_exists : Prop := ∀ {B : ArtinGalois.Fam.Base} (Δ : ArtinSoluble.Main.Data B), ArtinGalois.Data.CExists Δ.d9 ∧ ArtinGalois.Data.AxisExist Δ.d9

end ArtinGalois.J5
