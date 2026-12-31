import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ActionOnRootsOfUnity
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.InitialDataTwoPrimeModulus
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields

structure NN (N e e3 : ℕ) : Prop where
  ep : e.Prime
  e3p : e3.Prime
  ne : e ≠ e3
  eq : N = e * e3

namespace NN
variable {N e e3 : ℕ}

lemma pos (h : NN N e e3) : 0 < N := h.eq ▸ Nat.mul_pos h.ep.pos h.e3p.pos
lemma cop (h : NN N e e3) : e.Coprime e3 := (Nat.coprime_primes h.ep h.e3p).2 h.ne
lemma sq (h : NN N e e3) : Squarefree N := by
  rw [h.eq]
  exact (Nat.squarefree_mul h.cop).2 ⟨h.ep.prime.irreducible.squarefree, h.e3p.prime.irreducible.squarefree⟩
lemma mem (h : NN N e e3) {P : Ideal Zb} (hP : P.IsMaximal) (m : (N : Zb) ∈ P) : (e : Zb) ∈ P ∨ (e3 : Zb) ∈ P := by
  rw [h.eq, Nat.cast_mul] at m
  exact hP.isPrime.mem_or_mem m
lemma not_mem (h : NN N e e3) {P : Ideal Zb} (hP : P.IsMaximal) (a : (e : Zb) ∉ P) (b : (e3 : Zb) ∉ P) : (N : Zb) ∉ P :=
  fun m => (h.mem hP m).elim a b
end NN

end DworkFamily.Q.InitialDataTwoPrimeModulus
end
end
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
