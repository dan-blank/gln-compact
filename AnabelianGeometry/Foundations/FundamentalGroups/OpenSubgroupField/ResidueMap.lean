import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.NonNormalStatements
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.FixedFieldFixing
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus

noncomputable section

namespace PadicSections
namespace G
namespace InertiaResidueHom

open IntermediateField

theorem val_stab {L : Type} [Field L] (u : ValuationSubring L) (σ : L ≃+* L)
    (hσ : ∀ a, σ a ∈ u ↔ a ∈ u) (y : L) : u.valuation (σ y) < 1 ↔ u.valuation y < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, ← map_inv₀, hσ, map_eq_zero_iff σ σ.injective]

def resHom {K : Type} [Field K] (M : IntermediateField K (HE.Cl K)) (u : ValuationSubring (HE.Cl K)) :
    HE.below u →+* u.comap (algebraMap M (HE.Cl K)) where
  toFun a := ⟨algebraMap K M a, by
    change algebraMap M (HE.Cl K) (algebraMap K M a) ∈ u
    rw [← IsScalarTower.algebraMap_apply]; exact a.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

instance resHom_local {K : Type} [Field K] (M : IntermediateField K (HE.Cl K))
    (u : ValuationSubring (HE.Cl K)) : IsLocalHom (resHom M u) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
  have hb' : algebraMap K (HE.Cl K) (a : K) * ((b : M) : HE.Cl K) = 1 := by
    have := congrArg (fun z : u.comap (algebraMap M (HE.Cl K)) => ((z : M) : HE.Cl K)) hb
    simpa [resHom] using this
  have ha0 : (a : K) ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hb'; exact zero_ne_one hb'
  have hc : (a : K)⁻¹ ∈ HE.below u := by
    change algebraMap K (HE.Cl K) (a : K)⁻¹ ∈ u
    rw [map_inv₀, inv_eq_of_mul_eq_one_right hb']
    exact b.2
  exact isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, hc⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

end InertiaResidueHom
end G
end PadicSections
