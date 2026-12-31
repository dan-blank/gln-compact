import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.PrincipalMultiple

noncomputable section

namespace PadicSections
namespace G

open B Classical

namespace FiniteFunctionPairsProof

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem no_simple (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ))
    (hg1 : 1 ≤ g) {A B : HPlace k F} (hAB : A ≠ B) {h : F}
    (hh : IsDivOf k F h (Finsupp.single A 1 - Finsupp.single B 1)) : False := by
  have := hk
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  have hm := SimplePoleMembership.mem_simple hu hAB hh
  have hpole : HR.PoleEx B 1 h := by
    refine ⟨by simpa using SimplePoleDegree.mem_single hu hAB hh, fun hm0 => ?_⟩
    have e : (((1 : ℕ) : ℤ) - 1) • (Finsupp.single B (1:ℤ)) = (0 : ℤ) • Finsupp.single B (1:ℤ) := by
      norm_num
    rw [e] at hm0
    obtain ⟨t, ht⟩ := hu B
    have hv := ((OnePlaceRiemannRochSpace.mem_L_iff (K := k) B 0 h).1 hm0).2 t ht
    rw [neg_zero, zpow_zero] at hv
    exact ((hm B).1.1 ((B.1.valuation_le_one_iff h).1 hv)) rfl
  have hall : ∀ j : ℕ, ∃ f : F, HR.PoleEx B j f := fun j =>
    ⟨h ^ j, by simpa using HR.exactPole_pow hF hpole j⟩
  have hc := WeierstrassGapCount.gapCount hF hg B
  rw [Finset.filter_false_of_mem (fun j _ => not_not.2 (hall j)), Finset.card_empty] at hc
  omega

end FiniteFunctionPairsProof

end G
end PadicSections
