import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS

noncomputable section

namespace PadicSections
namespace G
namespace ValuationActionConjugation

open HE

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅ {L : Type} [Field L] (w : ValuationSubring L) (x : L) :
    w.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ w := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp : 0 < w.valuation x := (Valuation.pos_iff _).2 hx
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ hp]
    simp [hx, not_le]

variable {K : Type} [Field K]

theorem val_act (g : GK K) (u : ValuationSubring (Cl K)) (x : Cl K) :
    (act g u).valuation x < 1 ↔ u.valuation (g.symm x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅]
  simp [act, ValuationSubring.mem_comap, map_inv₀]

theorem mem_act (g : GK K) (u : ValuationSubring (Cl K)) (x : Cl K) :
    x ∈ act g u ↔ g.symm x ∈ u := by
  simp [act, ValuationSubring.mem_comap]

theorem act_mul (g h : GK K) (u : ValuationSubring (Cl K)) : act (g * h) u = act g (act h u) := by
  ext x
  simp only [mem_act]
  rfl

theorem act_one (u : ValuationSubring (Cl K)) : act (1 : GK K) u = u := by
  ext x
  simp only [mem_act]
  rfl

theorem inert_conj (g : GK K) {i : GK K} {u : ValuationSubring (Cl K)} (hi : InertAt i u) :
    InertAt (g * i * g⁻¹) (act g u) := by
  have e : ∀ a, g.symm ((g * i * g⁻¹) a) = i (g.symm a) := by
    intro a
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply, AlgEquiv.aut_inv]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, e, hi.1]
  · rw [val_act, map_sub, e]
    exact hi.2 _ ((mem_act g u a).1 ha)

theorem fr_conj (g : GK K) {p : ℕ} {i : GK K} {u : ValuationSubring (Cl K)} (hi : Fr p i u 1) :
    Fr p (g * i * g⁻¹) (act g u) 1 := by
  have e : ∀ a, g.symm ((g * i * g⁻¹) a) = i (g.symm a) := by
    intro a
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply, AlgEquiv.aut_inv]
  refine ⟨le_refl 1, fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, e, hi.2.1]
  · rw [val_act, map_sub, e, map_pow]
    exact hi.2.2 _ ((mem_act g u a).1 ha)

theorem below_act (g : GK K) (u : ValuationSubring (Cl K)) : below (act g u) = below u := by
  ext x
  simp only [below, ValuationSubring.mem_comap, mem_act]
  simp

end ValuationActionConjugation
end G
end PadicSections
