import Mathlib
import AnabelianGeometry.Foundations.NumberFields.PlacesAndPrimes.Localization

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open NumberField

theorem mem_act_iff_inv_apply_mem₂ (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (a : HE.Cl ℚ) :
    a ∈ HE.act g u ↔ g⁻¹ a ∈ u := by
  show g.symm a ∈ u ↔ _
  rw [AlgEquiv.aut_inv]

theorem valuation_act_lt_one_iff_rat (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) (a : HE.Cl ℚ) :
    (HE.act g u).valuation a < 1 ↔ u.valuation (g⁻¹ a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    mem_act_iff_inv_apply_mem₂, map_inv₀]
  simp

theorem apply_coe_Fx_of_mem (W : Subgroup (HE.GK ℚ)) {g : HE.GK ℚ} (hg : g ∈ W) (x : Fx W) :
    g (x : HE.Cl ℚ) = x :=
  (IntermediateField.mem_fixedField_iff W _).mp x.2 g hg

theorem pu_act_eq_of_mem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] {g : HE.GK ℚ} (hg : g ∈ W)
    (u : ValuationSubring (HE.Cl ℚ)) : pu W (HE.act g u) = pu W u := by
  ext x
  rw [mem_pu_iff_valuation_lt_one, mem_pu_iff_valuation_lt_one, valuation_act_lt_one_iff_rat, apply_coe_Fx_of_mem W (W.inv_mem hg)]

end RealQuadraticModularity
end G
end PadicSections
