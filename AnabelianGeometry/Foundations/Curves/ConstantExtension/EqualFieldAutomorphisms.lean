import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section
namespace PadicSections
namespace G

theorem valuationSubring_eq_top_of_comap_eq_top₂ {L E : Type} [Field L] [Field E] [Algebra L E] [Algebra.IsIntegral L E]
    (W : ValuationSubring E) (h : W.comap (algebraMap L E) = ⊤) : W = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hv := Valuation.valuationSubring.integers W.valuation
  have hL : ∀ c : L, algebraMap L E c ∈ W.valuation.valuationSubring := by
    intro c
    rw [W.valuationSubring_valuation]
    have : c ∈ W.comap (algebraMap L E) := h ▸ trivial
    exact this
  let φ : L →+* W.valuation.valuationSubring :=
    (algebraMap L E).codRestrict W.valuation.valuationSubring.toSubring hL
  have hi : IsIntegral W.valuation.valuationSubring x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id E) (by ext c; rfl)
      (Algebra.IsIntegral.isIntegral (R := L) x)
    simpa using this
  have := hv.mem_of_integral hi
  rw [Valuation.mem_integer_iff] at this
  exact (W.valuation_le_one_iff x).1 this


end G
end PadicSections
end
