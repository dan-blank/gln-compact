import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.FrobeniusDegree
import AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts
import AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaFixesConstants
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

def kummerExtensionField (p : ℕ) [Fact p.Prime] (u : HE.Cl (RatFunc (ZMod p))) :
    IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) :=
  IntermediateField.adjoin (RatFunc (ZMod p)) (HE.kSet (K := RatFunc (ZMod p)) p ∪ {u})

def KummerExtensionSeparable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (c : Fin m → HE.Cl (RatFunc (ZMod p))),
    (∀ i, c i ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∀ r : ℕ, r.Prime → r ≠ p → ∀ (k : Fin m → ℤ) (u : HE.Cl (RatFunc (ZMod p))),
      u ^ r = ∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i) →
      ∀ x ∈ kummerExtensionField p u, IsSeparable (RatFunc (ZMod p)) x

theorem fixes_constants_of_inertAt (p : ℕ) [Fact p.Prime] {E : Type} [Field E] [CharP E p]
    (W : ValuationSubring (HE.Cl E)) (g : HE.GK E) (hg : HE.InertAt g W) :
    ∀ c ∈ HE.kSet (K := E) p, g c = c := by
  intro c ⟨n, hn1, hc⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  have hK : p ^ n - 1 ≠ 0 := by
    have : 2 ≤ p ^ n := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn1)
    omega
  have hmem : c ∈ W := by
    by_cases h0 : c = 0
    · rw [h0]; exact W.zero_mem
    rw [← ValuationSubring.valuation_le_one_iff]
    by_contra hlt
    push Not at hlt
    have h1 := congrArg W.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 c h0 hc)
    rw [map_pow, map_one] at h1
    have := one_lt_pow₀ hlt hK
    rw [h1] at this
    exact lt_irrefl _ this
  have hgc : g c ^ (p ^ n) = g c := by rw [← map_pow, hc]
  have hδ : (g c - c) ^ (p ^ n) = g c - c := by rw [sub_pow_char_pow, hgc, hc]
  by_contra hne
  have h0 : g c - c ≠ 0 := sub_ne_zero.mpr hne
  have h1 := congrArg W.valuation (pow_pow_sub_one_eq_one p n hp2 hn1 _ h0 hδ)
  rw [map_pow, map_one] at h1
  have := pow_lt_one₀ zero_le (hg.2 c hmem) hK
  rw [h1] at this
  exact lt_irrefl _ this

end G
end PadicSections
