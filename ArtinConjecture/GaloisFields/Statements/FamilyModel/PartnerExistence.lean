import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false

namespace ArtinGalois.J5

def PartnerB2_exists : Prop := ∀ {B : ArtinGalois.Fam.Base} (Δ : ArtinSoluble.Main.Data B), ArtinGalois.Data.CExists Δ.d9 ∧ ArtinGalois.Data.AxisExist Δ.d9

end ArtinGalois.J5
