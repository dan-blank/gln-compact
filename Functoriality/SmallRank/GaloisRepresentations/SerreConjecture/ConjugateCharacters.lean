import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineDeterminant
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
import Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.OrdinaryFamily
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb} {s : G}
theorem res_comp (j : Qb →+* Ql l) (s : G) (γ : PadicHodge.Γ l) : res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * res j γ * s := by
  have e : ∀ y, s (res (j.comp (s : Qb →+* Qb)) γ y) = res j γ (s y) := fun y => j.injective (by
    have := res_spec (j.comp (s : Qb →+* Qb)) γ y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this
    rw [this, res_spec])
  ext y
  have := e y
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← this]
  exact (s.symm_apply_apply _).symm
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
open PolarisedDeformation (eta)
open TotallyRealModularity.SerreNebentypus (eQ)
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
end TotallyRealModularity.H.i
end
end
