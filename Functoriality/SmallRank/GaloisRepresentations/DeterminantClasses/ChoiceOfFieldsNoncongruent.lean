import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ActionOnRootsOfUnity
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.InitialDataTwoPrimeModulus
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.PolarisedTypeConjugation

lemma pow_cast {N e : ℕ} [NeZero N] [NeZero e] (d : e ∣ N) {M : Type} [Monoid M] {x : M} (h : x ^ e = 1) (a : ZMod N) :
    x ^ a.val = x ^ (ZMod.castHom d (ZMod e) a).val := by
  have : (ZMod.castHom d (ZMod e) a) = ((a.val : ℕ) : ZMod e) := by
    rw [← map_natCast (ZMod.castHom d (ZMod e)), ZMod.natCast_zmod_val]
  rw [this, ZMod.val_natCast, ← pow_eq_pow_mod _ h]

end DworkFamily.Q.InitialDataTwoPrimeModulus
end
end
