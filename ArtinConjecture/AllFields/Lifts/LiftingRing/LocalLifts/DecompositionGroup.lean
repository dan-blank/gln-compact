import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts.PadicPowers
import ArtinConjecture.AllFields.Lifts.LiftingRing.CarryCocycle
import ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open ArtinSoluble Gal Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {φ τ g : Dec v}

scoped instance compact_dec : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact

end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
