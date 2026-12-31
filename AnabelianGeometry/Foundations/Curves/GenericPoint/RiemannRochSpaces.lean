import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem zpow_le_zpow_of_le_one_of_ne_zero₂ {G : Type} [LinearOrderedCommGroupWithZero G] {x : G} (hx0 : x ≠ 0)
    (hx : x ≤ 1) {m m' : ℤ} (h : m ≤ m') : x ^ m' ≤ x ^ m := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m' = m + j := ⟨(m' - m).toNat, by omega⟩
  rw [hj, zpow_add₀ hx0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one₀ zero_le' hx)

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem riemannRochSpace_mono₇ {E E' : HDiv k F} (h : E ≤ E') : LSp E ≤ LSp E' := by
  intro f hf
  rw [mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro V t ht
  refine (hf V t ht).trans (zpow_le_zpow_of_le_one_of_ne_zero₂ (PadicSections.B.Voc_unif_ne_zero V ht) ht.1.le ?_)
  have := h V
  omega

theorem riemannRoch_all_function_fields : PadicSections.V.RiemannRochAlgClosed.{0} := fun k F _ _ _ _ hF g hg => by
  obtain ⟨K, -, -, -, -, h⟩ := PadicSections.V.riemannRoch_form_divisor k F hF g hg
  exact ⟨K, h⟩

end G
end PadicSections

end
