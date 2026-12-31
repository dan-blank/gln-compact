import ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheoremFamilies
set_option autoImplicit false
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.FiniteOrderPointsDense
def FiniteOrderDenseAll : Prop := ∀ [CanP], ArtinGalois.ZW.FiniteOrderDenseAll
end ArtinGalois.FiniteOrderPointsDense
