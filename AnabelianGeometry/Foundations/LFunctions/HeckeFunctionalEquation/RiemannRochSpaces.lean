import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_unif_pos₂ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) :
    0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

theorem valuation_unif_zpow_le_iff₅ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  (zpow_right_strictAnti₀ (valuation_unif_pos₂ ht) ht.1).le_iff_ge

theorem valuation_unif_zpow_inj₃ {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m = V.1.valuation t ^ n ↔ m = n :=
  (zpow_right_strictAnti₀ (valuation_unif_pos₂ ht) ht.1).injective.eq_iff

theorem isDivOf_unique_of_exists_unif₂ (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {a : K}
    {D E : B.HDiv ka K} (hD : B.IsDivOf ka K a D) (hE : B.IsDivOf ka K a E) : D = E := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have := (hD V t ht).symm.trans (hE V t ht)
  exact (valuation_unif_zpow_inj₃ ht _ _).1 this

theorem inL_iff_nonneg_add (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {a : K}
    {E : B.HDiv ka K} (hE : B.IsDivOf ka K a E) (D : B.HDiv ka K) :
    B.InL D a ↔ 0 ≤ E + D := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hu V
    have := h V t ht
    rw [hE V t ht, valuation_unif_zpow_le_iff₅ ht] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
    omega
  · intro h V t ht
    rw [hE V t ht, valuation_unif_zpow_le_iff₅ ht]
    have := h V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this
    omega

end FunctionFieldLFunctionRoots
end G
end PadicSections
