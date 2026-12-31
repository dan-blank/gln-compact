import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.HeckeCharacter

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalDivisorValuation

open PadicSections.B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem unif_pos {V : HPlace ka K} {t : K} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem div_unique (hu : ∀ V : HPlace ka K, ∃ t : K, IsUnif V t) {a : K} {P Q : HDiv ka K}
    (hP : IsDivOf ka K a P) (hQ : IsDivOf ka K a Q) : P = Q := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have h := (hP V t ht).symm.trans (hQ V t ht)
  exact zpow_right_injective₀ (unif_pos ht) (ne_of_lt ht.1) h

theorem div_mul {a b : K} {P Q : HDiv ka K} (hP : IsDivOf ka K a P) (hQ : IsDivOf ka K b Q) :
    IsDivOf ka K (a * b) (P + Q) := by
  intro V t ht
  rw [map_mul, hP V t ht, hQ V t ht, Finsupp.add_apply, zpow_add₀ (unif_pos ht).ne']

theorem const_val {c : ka} (hc : c ≠ 0) (V : HPlace ka K) : V.1.valuation (algebraMap ka K c) = 1 := by
  have h1 : V.1.valuation (algebraMap ka K c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap ka K c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap ka K c) ≠ 0 := by
    simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

end PrincipalDivisorValuation
end G
end PadicSections
