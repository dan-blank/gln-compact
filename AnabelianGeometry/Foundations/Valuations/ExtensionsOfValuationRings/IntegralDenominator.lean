import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace IntegralClosureFractions

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']
theorem cmp_le (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (b : F) :
    W.valuation (algebraMap F F' b) ≤ 1 ↔ V.valuation b ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hW,
    ValuationSubring.mem_comap]

theorem cmp_lt (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (b : F) :
    W.valuation (algebraMap F F' b) < 1 ↔ V.valuation b < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hb' : algebraMap F F' b ≠ 0 := (map_ne_zero _).2 hb
  have e1 : V.valuation b < 1 ↔ ¬ V.valuation b⁻¹ ≤ 1 := by
    rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hb), inv_inv]
  have e2 : W.valuation (algebraMap F F' b) < 1 ↔ ¬ W.valuation (algebraMap F F' b⁻¹) ≤ 1 := by
    rw [map_inv₀ (algebraMap F F'), not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hb'), inv_inv]
  rw [e1, e2, cmp_le V W hW]

theorem cmp_eq (V : ValuationSubring F) (W : ValuationSubring F')
    (hW : W.comap (algebraMap F F') = V) (b : F) :
    W.valuation (algebraMap F F' b) = 1 ↔ V.valuation b = 1 := by
  have h1 := cmp_le V W hW b
  have h2 := cmp_lt V W hW b
  refine ⟨fun h => le_antisymm (h1.1 h.le) (not_lt.1 fun h' => ?_),
    fun h => le_antisymm (h1.2 h.le) (not_lt.1 fun h' => ?_)⟩
  · exact (lt_irrefl (1 : _)) (h ▸ h2.2 h')
  · exact (lt_irrefl (1 : _)) (h ▸ h2.1 h')


end IntegralClosureFractions
end G
end PadicSections
