import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.ValuationLemmas
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.PlaceTrace

namespace PadicSections
namespace G

open PadicSections.B

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_unif_zpow_inj₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) {a b : ℤ}
    (h : V.1.valuation t ^ a = V.1.valuation t ^ b) : a = b := by
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h1 : V.1.valuation t ≠ 1 := ne_of_lt ht.1
  exact zpow_right_injective₀ (zero_lt_iff.2 h0) h1 h

theorem isDivOf_unique₄ (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv k F}
    (hD : IsDivOf k F f D) (hD' : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  exact valuation_unif_zpow_inj₂ ht ((hD V t ht).symm.trans (hD' V t ht))

end One

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

section Two

variable {k F F₁ : Type} [Field k] [Field F] [Field F₁] [Algebra k F] [Algebra F F₁] [Algebra k F₁]

theorem valuation_algebraMap_eq_one_of_liesOver {W : HPlace k F₁} {V : HPlace k F} (hO : PlaceLiesOver₂ W V) {u : F}
    (hu : V.1.valuation u = 1) : W.1.valuation (algebraMap F F₁ u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : u ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hu.le
  have h2 : u⁻¹ ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hu, inv_one])
  refine PadicSections.H.valuation_eq_one_of_mem_of_inv_mem₂₃ ((_root_.map_ne_zero _).2 hu0) ((hO u).1 h1) ?_
  rw [← map_inv₀]; exact (hO _).1 h2

end Two

end G
end PadicSections
