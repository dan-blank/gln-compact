import ArtinConjecture.SolubleLayers.Lagrangians.LimitRings
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
namespace ArtinSoluble.T
open Filter Ultra IsLocalRing Topology
variable {F A O : Type} [NormedField F] [IsUltrametricDist F] [CommRing A]

noncomputable def limPt (x : ℕ → A →+* Ball F) : A →+* Ball (Ultra F) := Ball.lim.comp (RingHom.pi x)
noncomputable abbrev centre (x : ℕ → A →+* Ball F) : Ideal A := (maximalIdeal _).comap (limPt x)
variable [CompleteSpace F] [IsAlgClosed F] [CharZero F] {p : ℕ} [Fact p.Prime] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (hp : ‖(p : F)‖ < 1) (j : O →+* Ball F) {l : ℕ}

include hp
variable [IsDomain A] (f : MvPowerSeries (Fin l) O →+* A) (hi : Function.Injective f) (hf : f.Finite)
include hi hf
end ArtinSoluble.T
