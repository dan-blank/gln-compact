import Mathlib
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.GenusZero
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace RatFuncLinearPrimes

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero

variable {k : Type} [Field k]

theorem isFunField : B.IsFunField k (RatFunc k) := by
  have hT : Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X
  have hC : ∀ c : k, IsAlgebraic k (RatFunc.C c : RatFunc k) := fun c => by
    rw [← RatFunc.algebraMap_eq_C]; exact isAlgebraic_algebraMap c
  have hX : ¬ ∃ c, (RatFunc.X : RatFunc k) = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact hT (hc ▸ hC c)
  refine ⟨⟨{RatFunc.X}, ?_⟩, ⟨RatFunc.X, hT, RatFunc.isAlgebraic_adjoin_simple_X' _ hX⟩, ?_⟩
  · rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  · intro a ha
    by_contra hn
    refine RatFunc.transcendental_of_ne_C a ?_ ha
    rintro ⟨c, rfl⟩
    exact hn ⟨c, (RatFunc.algebraMap_eq_C (K := k)) ▸ rfl⟩

def ue (e : k) : HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C e}
  isPrime := (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C e)).isPrime
  ne_bot := by simpa using X_sub_C_ne_zero e

theorem lin (e : k) : (RatFunc.X - RatFunc.C e : RatFunc k) = algebraMap k[X] (RatFunc k) (X - C e) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem wv_ue_X_sub_C_self (e : k) : wv (some (ue e)) (RatFunc.X - RatFunc.C e) = exp (-1) := by
  rw [lin]
  show (ue e).valuation (RatFunc k) _ = _
  rw [HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_singleton _ (X_sub_C_ne_zero e) rfl]

theorem wv_some_X_sub_C_ne_one_iff (u : HeightOneSpectrum k[X]) (e : k) :
    wv (some u) (RatFunc.X - RatFunc.C e) ≠ 1 ↔ u = ue e := by
  rw [lin]
  constructor
  · intro h
    have hl : wv (some u) (algebraMap k[X] (RatFunc k) (X - C e)) < 1 :=
      lt_of_le_of_ne (wv_some_polynomial_le_one u _) h
    have hm := (wv_some_polynomial_lt_one_iff u _).1 hl
    have hle : (ue e).asIdeal ≤ u.asIdeal := by
      show Ideal.span {X - C e} ≤ u.asIdeal
      rw [Ideal.span_le]; simpa using hm
    exact HeightOneSpectrum.ext ((((ue e).isMaximal).eq_of_le u.isPrime.ne_top hle).symm)
  · rintro rfl
    rw [← lin, wv_ue_X_sub_C_self]
    exact ne_of_lt e1_lt

theorem wv_none_X_sub_C (e : k) : wv none (RatFunc.X - RatFunc.C e) = exp 1 := by
  rw [lin, wv_none_polynomial_eq_exp_natDegree (X_sub_C_ne_zero e), natDegree_X_sub_C]; rfl

open KummerReductionSourceData CharacterLPolynomial

end RatFuncLinearPrimes
end G
end PadicSections
