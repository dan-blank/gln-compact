import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Z Place
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p} {S : Set (Place p)} {G : ℕ → Subgroup GQ} {S' : ℕ → Set QPlace}

theorem tendsto_ofAbsGaloisRat {v : QPlace} {d : ℕ → GQ} (h : ∀ᶠ m in NatHyperfilter, d m ∈ v.D) :
    Tendsto (fun m => ofAbsGaloisRat p (d m)) NatHyperfilter (𝓝 (ofSeq p d)) := by
  have t := tendsto_ultralimit fun m => ofAbsGaloisRat p (d m)
  rwa [(bijOn_ofQ v).1.injOn (ofSeq_mem_D h) ((ofQ p v).isClosed_D.mem_of_tendsto t (h.mono fun _ => ofAbsGaloisRat_mem_D_ofQ.2))
    ((toAbsGaloisRat_ofSeq d).trans (ulim_eq_of_tendsto ((((map_continuous (toAbsoluteGalois p)).tendsto _).comp t).congr fun _ => toAbsGaloisRat_ofAbsGaloisRat _)))]

end ArtinSoluble.L.Multivectors
