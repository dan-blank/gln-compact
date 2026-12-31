import ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangePoints
set_option autoImplicit false
open ArtinGalois.Fam (CanP)
namespace ArtinGalois.ApproximantBaseChange
def ApproximantFormsAll : Prop := ∀ [CanP], ArtinGalois.ZV.ApproximantEulerConvergence
def BaseChangeFormAll : Prop := ∀ [CanP], ArtinGalois.ZV.CuspidalBaseChangeIsForm
def BaseChangeConverseAll : Prop := ∀ [CanP], ArtinGalois.BaseChangeFormConverse.BaseChangeConverse
end ArtinGalois.ApproximantBaseChange
