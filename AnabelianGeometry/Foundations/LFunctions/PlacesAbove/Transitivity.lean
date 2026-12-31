import Mathlib
import AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs
import AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G
namespace GaloisActionOnPlaces₄

variable {K : Type} [Field K]

theorem act_mul (a b : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.act (a * b) u = HE.act a (HE.act b u) := by
  ext z
  simp only [HE.act, ValuationSubring.mem_comap]
  rfl

theorem act_self (g : HE.GK K) (u : ValuationSubring (HE.Cl K)) (hg : ∀ a, g a ∈ u ↔ a ∈ u) :
    HE.act g u = u := by
  ext z
  simp only [HE.act, ValuationSubring.mem_comap]
  have := hg (g.symm z)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem below_act (σ : HE.GK K) (u : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act σ u) = HE.below u := by
  ext a
  simp only [HE.below, HE.act, ValuationSubring.mem_comap]
  change σ.symm (algebraMap K (HE.Cl K) a) ∈ u ↔ _
  rw [AlgEquiv.commutes]

theorem const_mem {F : Type} [Field F] (ka' : Subfield F) [Finite ka'] (w : ValuationSubring F)
    (c : ka') : (c : F) ∈ w := by
  let _ : Fintype ka' := Fintype.ofFinite ka'
  have hx : (c : F) ^ Fintype.card ka' = c := by
    rw [← SubmonoidClass.coe_pow, FiniteField.pow_card]
  by_contra hxs
  rw [← w.valuation_le_one_iff, not_le] at hxs
  have h2 : 1 < Fintype.card ka' := Fintype.one_lt_card
  have := lt_self_pow₀ hxs h2
  rw [← map_pow, hx] at this
  exact lt_irrefl _ this

end GaloisActionOnPlaces₄
end G
end PadicSections
