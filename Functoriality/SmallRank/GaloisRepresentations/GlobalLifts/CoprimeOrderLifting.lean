import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalLiftingRing
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TotallyRealModularity.KhareWintenbergerLifts
open PolarisedDeformation (integralCyclotomicChar One loI lam IsCop)

namespace TotallyRealModularity.InverseCyclotomicDetLifts
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

theorem push_push {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) (ρ : Rep 2 A) : push g (push f ρ) = push (g.comp f) ρ := by
  funext x; ext i j; simp [push, Matrix.GeneralLinearGroup.map_apply]

theorem det_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (s : Rep 2 A) (g : G) :
    (push f s g).val.det = f (s g).val.det := (RingHom.map_det f (s g).val).symm

end TotallyRealModularity.InverseCyclotomicDetLifts
end
