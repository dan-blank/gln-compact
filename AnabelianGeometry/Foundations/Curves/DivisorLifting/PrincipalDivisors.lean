import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem isDivOf_mul₃ {f g : F} {D D' : HDiv K F} (hf : IsDivOf K F f D)
    (hg : IsDivOf K F g D') : IsDivOf K F (f * g) (D + D') := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_pow₃ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) (n : ℕ) :
    IsDivOf K F (f ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul,
    mul_comm]

theorem place_valuation_algebraMap_eq_one₅ {c : K} (hc : c ≠ 0) (V : HPlace K F) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have ha : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have hb : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have hm : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm ha ?_
  by_contra hlt
  push Not at hlt
  have : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) < 1 :=
    lt_of_le_of_lt ((mul_le_mul' le_rfl hb).trans (mul_one _).le) hlt
  rw [hm] at this
  exact lt_irrefl _ this

theorem isDivOf_algebraMap {c : K} (hc : c ≠ 0) : IsDivOf K F (algebraMap K F c) 0 := fun V t _ => by
  rw [place_valuation_algebraMap_eq_one₅ hc V, Finsupp.zero_apply, zpow_zero]

end

end G
end PadicSections
