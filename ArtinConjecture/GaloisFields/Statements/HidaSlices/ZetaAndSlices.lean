import ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
import ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
import ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeConverse
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (CanP)
open ArtinGalois.ZW (Reached IsBase IsBaseChangeFamily)
open ArtinGalois.ZV (AllSl)
open scoped Classical
noncomputable section
namespace ArtinGalois.SlicedFamiliesZeta
section concl
variable [CanP]
def SlicedOverBaseField : Prop := AllSl fun _ D _ _ _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ArtinGalois.ZZ.Sliced X
def SlicedOverExtension : Prop := AllSl fun _ D _ A _ _ _ _ _ Sl Bz => ∀ X : Family Bz (LimitField.ofField _ D.K) Sl.Λ, IsBase Sl X →
  ∀ (R : Reached D A) (Y : Family Bz R.L Sl.Λ), IsBaseChangeFamily X R Y → ArtinGalois.ZZ.Sliced Y
end concl
def CentralCharacterCongruenceOfFamily : Prop := ∀ [CanP], ArtinGalois.Fam.FamilyAxisTheorem → ArtinGalois.ZV.CentralCharacterCongruence
def SlicedOfBaseAndExtension : Prop := ∀ [CanP], SlicedOverBaseField → SlicedOverExtension → ArtinGalois.ZV.FamiliesAreSliced
end ArtinGalois.SlicedFamiliesZeta
