import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.SquareZeroDeterminants
import AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def WeilDataMovable : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (Y : Finset (B.HPlace ka K)), WeilDifferentialData ka K g K0 om →
  ∃ (K0' : B.HDiv ka K) (om' : (B.HPlace ka K → K) →ₗ[ka] ka), WeilDifferentialData ka K g K0' om' ∧ ∀ x ∈ Y, K0' x = 0

theorem ne_zero_of_isUnif₇ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {V : B.HPlace ka K} {t : K}
    (ht : B.IsUnif V t) : t ≠ 0 := by
  rintro rfl
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ V.1 := by
    by_contra h
    push Not at h
    exact V.2.2 (eq_top_iff.2 fun y _ => h y)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have h1 : 1 < V.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have h2 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 _ h2
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at h3
  exact inv_ne_zero hx0 h3

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
