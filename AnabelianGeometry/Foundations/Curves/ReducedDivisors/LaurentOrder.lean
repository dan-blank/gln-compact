import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LaurentResidues

namespace PadicSections
namespace G

open B V

theorem zpow_le_zpow_iff_of_ne_zero_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : γ ≠ 0)
    (h1 : γ < 1) {a b : ℤ} : γ ^ a ≤ γ ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) h1

theorem isDivOf_unique_of_isUnif {k F : Type} [Field k] [Field F] [Algebra k F]
    (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv k F}
    (hD : IsDivOf k F f D) (hD' : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hunif V
  have e := (hD V t ht).symm.trans (hD' V t ht)
  have h0 := Voc_unif_ne_zero V ht
  have a := (zpow_le_zpow_iff_of_ne_zero_of_lt_one h0 ht.1 (a := D V) (b := D' V)).1 e.le
  have b := (zpow_le_zpow_iff_of_ne_zero_of_lt_one h0 ht.1 (a := D' V) (b := D V)).1 e.ge
  omega

end G
end PadicSections
