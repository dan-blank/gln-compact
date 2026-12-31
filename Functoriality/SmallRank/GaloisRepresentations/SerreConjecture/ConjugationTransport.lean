import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Finiteness
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ResidualData
import Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs aM)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.g
variable {l : ℕ} [Fact l.Prime]

lemma push_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {u : GL (Fin 2) A}
    (h : ∀ i j, f ((u.val - 1) i j) = 0) : map f u = 1 := Units.ext (by
  ext i j
  have := h i j
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  change f (u.val i j) = _
  rw [this]
  by_cases c : i = j <;> simp [Matrix.one_apply, c])

end TotallyRealModularity.H.g
end
end
