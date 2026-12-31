import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremMeasure
set_option autoImplicit false
open ArtinGalois.Data ArtinGalois.BMid
namespace ArtinGalois.AutomorphyLiftingGlobalData
def BaseFieldDataClaims : Prop := (∀ d : I1, d.Claims) ∧ ∀ (d1 : I1) (d : I2 d1), d.Claims
def DihedralFieldOfPoitouTate : Prop := BaseFieldDataClaims → CharactersWithLocalConditions.Chebotarev → CharactersWithLocalConditions.PoitouTate → AuxiliaryFieldExists
end ArtinGalois.AutomorphyLiftingGlobalData
