import Mathlib
import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

theorem mem_valuationSubring_of_pow_eq_self {L : Type} [Field L] (v : ValuationSubring L) (x : L) (n : ℕ) (hn : 1 < n)
    (hx : x ^ n = x) : x ∈ v := by
  by_contra hxs
  rw [← v.valuation_le_one_iff, not_le] at hxs
  have := lt_self_pow₀ hxs hn
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

theorem card_fixed_pow_prime_pow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) (ha : 1 ≤ a) :
    Nat.card {x : HE.Cl K // x ^ p ^ a = x} = p ^ a := by
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  classical
  set f : Polynomial (HE.Cl K) := Polynomial.X ^ p ^ a - Polynomial.X with hfd
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : f.natDegree = p ^ a := FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (by omega) hp1
  have hsep : f.Separable := galois_poly_separable p (p ^ a) (dvd_pow_self p (by omega))
  have hspl : Polynomial.Splits (f.map (algebraMap (HE.Cl K) (HE.Cl K))) := IsAlgClosed.splits _
  have hc := Polynomial.card_rootSet_eq_natDegree (K := HE.Cl K) hsep hspl
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; positivity)
  have he : Nat.card {x : HE.Cl K // x ^ p ^ a = x} = Fintype.card (f.rootSet (HE.Cl K)) := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro x
    rw [Polynomial.mem_rootSet]
    simp [f, hf0, sub_eq_zero]
  rw [he, hc, hdeg]

end AffineCurveCorrespondences
end G
end PadicSections
