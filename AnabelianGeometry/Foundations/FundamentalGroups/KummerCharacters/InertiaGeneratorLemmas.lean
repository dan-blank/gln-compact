import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower
import AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.RationalPlaces

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

theorem place_valuation_algebraMap_eq_one₁₀ {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F) (d : K)
    (hd : d ≠ 0) : V.1.valuation (algebraMap K F d) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 d)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 d⁻¹)
  refine eq_one_of_le_one_of_mul_eq_one h1 h2 ?_
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hd, map_one, map_one]

variable {k' : Type} [Field k'] [IsAlgClosed k']

theorem isUnif_X_sub_C_of_overPt (V : HPlace k' (RatFunc k')) (c : k') (hV : OverPt (some c) V) :
    IsUnif V (RatFunc.X - algebraMap k' (RatFunc k') c) := by
  have hV' : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 := hV
  have hX : V.1.valuation (RatFunc.X : RatFunc k') ≤ 1 := by
    have : (RatFunc.X : RatFunc k') = (RatFunc.X - algebraMap k' (RatFunc k') c) +
        algebraMap k' (RatFunc k') c := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hV'.le ((V.1.valuation_le_one_iff _).2 (V.2.1 c)))
  obtain ⟨b, hb⟩ := exists_isUnif_X_sub_of_valuation_le_one V hX
  by_cases hbc : b = c
  · rw [← hbc]; exact hb
  exfalso
  have e : RatFunc.X - algebraMap k' (RatFunc k') c = (RatFunc.X - algebraMap k' (RatFunc k') b) +
      algebraMap k' (RatFunc k') (b - c) := by rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k' (RatFunc k') (b - c)) = 1 :=
    place_valuation_algebraMap_eq_one₁₀ V _ (sub_ne_zero.2 hbc)
  have h2 := Valuation.map_add_eq_of_lt_left (v := V.1.valuation)
    (x := algebraMap k' (RatFunc k') (b - c)) (y := RatFunc.X - algebraMap k' (RatFunc k') b)
    (by rw [h1]; exact hb.1)
  rw [e, add_comm, h2, h1] at hV'
  exact lt_irrefl _ hV'

omit [IsAlgClosed k'] in
theorem valuation_X_sub_C_eq_one_of_ne (V : HPlace k' (RatFunc k')) (c c' : k') (hV : OverPt (some c) V)
    (hc : c' ≠ c) : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c') = 1 := by
  have hV' : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') c) < 1 := hV
  have e : RatFunc.X - algebraMap k' (RatFunc k') c' = (RatFunc.X - algebraMap k' (RatFunc k') c) +
      algebraMap k' (RatFunc k') (c - c') := by rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k' (RatFunc k') (c - c')) = 1 :=
    place_valuation_algebraMap_eq_one₁₀ V _ (sub_ne_zero.2 hc.symm)
  rw [e, add_comm, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact hV'), h1]

omit [IsAlgClosed k'] in
theorem isUnif_inv_X_of_overPt_infty (V : HPlace k' (RatFunc k')) (hV : OverPt none V) :
    IsUnif V (RatFunc.X : RatFunc k')⁻¹ := isUnif_inv_X_of_one_lt_valuation V hV

omit [IsAlgClosed k'] in
theorem inf_other (V : HPlace k' (RatFunc k')) (hV : OverPt none V) (c : k') :
    V.1.valuation ((RatFunc.X - algebraMap k' (RatFunc k') c) * (RatFunc.X : RatFunc k')⁻¹) = 1 := by
  have hV' : 1 < V.1.valuation (RatFunc.X : RatFunc k') := hV
  have hX0 : (RatFunc.X : RatFunc k') ≠ 0 := RatFunc.X_ne_zero
  have e : (RatFunc.X - algebraMap k' (RatFunc k') c) * (RatFunc.X : RatFunc k')⁻¹ =
      1 - algebraMap k' (RatFunc k') c * (RatFunc.X : RatFunc k')⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hX0]
  rw [e]
  apply Valuation.map_one_sub_of_lt
  rw [map_mul, map_inv₀]
  calc V.1.valuation (algebraMap k' (RatFunc k') c) * (V.1.valuation RatFunc.X)⁻¹
      ≤ 1 * (V.1.valuation RatFunc.X)⁻¹ :=
        mul_le_mul' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) le_rfl
    _ = (V.1.valuation RatFunc.X)⁻¹ := one_mul _
    _ < 1 := inv_lt_one_of_one_lt₀ hV'

end HR
end G
end PadicSections
