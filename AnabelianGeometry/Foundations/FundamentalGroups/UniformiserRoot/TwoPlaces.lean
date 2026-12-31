import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.DivisibleDivisor
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Statement
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover

noncomputable section

namespace PadicSections
namespace G
namespace TwoPlaceKummerRoot

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem val_one {E : Type} [Field E] [Algebra L E] (W : ValuationSubring E) (V : HPlace k L)
    (hW : W.comap (algebraMap L E) = V.1) (x : L) (hx : V.1.valuation x = 1) :
    W.valuation (algebraMap L E x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : x ∈ V.1 := (V.1.valuation_le_one_iff x).1 hx.le
  have h2 : x⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [← hW] at h1 h2
  have a1 : W.valuation (algebraMap L E x) ≤ 1 := (W.valuation_le_one_iff _).2 h1
  have a2 : W.valuation (algebraMap L E x⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : W.valuation (algebraMap L E x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hx0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

theorem deg_single (hB : twBase k L A l) (V : HPlace k L) : HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  obtain ⟨hk, hF, -⟩ := hB
  haveI := hk
  have h1 : V.deg = 1 := (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.1 V
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1]
  simp

end TwoPlaceKummerRoot
end G
end PadicSections

end
