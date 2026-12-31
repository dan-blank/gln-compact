import ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
import ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
def PatF : Prop := AllFake fun _ B D _ _ _ 𝓕 L => ∀ X : Family B L 𝓕.HeckeRingScalarExtension, IsFakeZ 𝓕 X → Patched X ∧
  ∀ F : Flip B, D.K.fixingSubgroup ≤ F.k.toSubgroup → IsMixedPlaceSet D F.mixed → PatchedF X F
def PatFN : Prop := FIn → CommensurableTensorLatticeExists → TensoredComplexIsLevel → LocWell → AvatarLocalAgreement → PatF
end ArtinGalois.ZZ
