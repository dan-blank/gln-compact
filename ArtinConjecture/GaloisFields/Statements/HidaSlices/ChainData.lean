import ArtinConjecture.GaloisFields.Statements.HidaSlices.IwasawaFiniteness
set_option autoImplicit false
open NumberField Filter Topology
open ArtinGalois.Fam (CanP Datum ContainsBadPlacesAbove WeightGroup Arith IsForm IsCuspidalBaseChange₃ Toral)
open DworkFamily.St (Gal)
open ArtinGalois.Z (Under)
open scoped Classical
noncomputable section
namespace ArtinGalois.ChainDataNoPatchingPrimes
variable {J : ArtinGalois.Fam.Base}
structure LiesOverAwayFromR (D D' : Datum J) where
  hF : D.F ≤ D'.F
  reach : ArtinGalois.Fam.Reach D.K D'.K
  hP : ∀ v', v' ∈ D'.P ↔ ∃ v ∈ D.P, ArtinGalois.Fam.PlaceLiesAbove v' v
  ν : WeightGroup D' →* WeightGroup D
  cont : Continuous ν
end ArtinGalois.ChainDataNoPatchingPrimes
