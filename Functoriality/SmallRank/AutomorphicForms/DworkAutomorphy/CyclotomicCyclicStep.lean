import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace CyclotomicCyclicStep
variable {N n u : ℕ} {K : Fld}

lemma actsOnRootsOfUnityByPow_mul₂ {g h : G} {a b : ZMod N} (hN : 0 < N) (hg : ActsOnRootsOfUnityByPow N g a) (hh : ActsOnRootsOfUnityByPow N h b) : ActsOnRootsOfUnityByPow N (g * h) (a * b) := by
  intro z hz
  have : NeZero N := ⟨hN.ne'⟩
  rw [AlgEquiv.mul_apply, hh z hz, map_pow, hg z hz, ← pow_mul, ZMod.val_mul]
  exact pow_eq_pow_mod _ hz

end CyclotomicCyclicStep
end DworkFamily
