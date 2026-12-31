import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.GaloisActionOnPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FrobeniusRootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConjugationOpen

open CapD GenusZeroPrimeToP GaloisActionOnPlaces₂

variable {K : Type} [Field K]

theorem fr_conj {p n : ℕ} {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.Fr p g u n)
    (s : HE.GK K) : HE.Fr p (s * g * s⁻¹) (HE.act s u) n := by
  have key : ∀ a, (s * g * s⁻¹) a = s (g (s.symm a)) := fun a => rfl
  refine ⟨h.1, fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, key, AlgEquiv.symm_apply_apply, h.2.1]
  · change (u.comap (s.symm : HE.Cl K →+* HE.Cl K)).valuation _ < 1
    rw [comap_valuation_lt_one_iff_map]
    change u.valuation (s.symm ((s * g * s⁻¹) a - a ^ (p ^ n))) < 1
    rw [map_sub, map_pow, key, AlgEquiv.symm_apply_apply]
    exact h.2.2 _ ha

end FrobeniusConjugationOpen
end G
end PadicSections
