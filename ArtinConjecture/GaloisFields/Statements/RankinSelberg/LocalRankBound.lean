import ArtinConjecture.GaloisFields.Statements.RankinSelberg.EllipticLocal
import ArtinConjecture.GaloisFields.Statements.RankinSelberg.DistinctConstituents
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.FamilyConductorBounds
def EntMatchL3 : Prop := ArtinGalois.InducedOftenGood.BCExact → ArtinGalois.BaseChangeIntermediate.NearPar → EntMatchL2
end ArtinGalois.FamilyConductorBounds
