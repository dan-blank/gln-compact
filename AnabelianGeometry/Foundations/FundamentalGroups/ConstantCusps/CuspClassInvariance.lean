import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.FrobeniusPower
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConjugateStabilizers
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.FrobeniusTranslate
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero
open Pointwise

theorem exists_image_conj_eq_image_conj {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) (Z : Set F) (w e : E)
    (fi y : F) (hf0 : e⁻¹ * w ∈ F)
    (inc1 : ∀ z ∈ Z, ∃ z' ∈ Z, e⁻¹ * ((fi * z * fi⁻¹ : F) : E) * e⁻¹⁻¹ = ((y * z' * y⁻¹ : F) : E))
    (inc2 : ∀ z ∈ Z, ∃ z' ∈ Z, e * ((y * z * y⁻¹ : F) : E) * e⁻¹ = ((fi * z' * fi⁻¹ : F) : E)) :
    ∃ f : F, (fun z : F => w * (z : E) * w⁻¹) '' Z = (fun z : F => (f : E) * z * (f : E)⁻¹) '' Z := by
  set cc : E := e * (e⁻¹ * w) * (y : E)⁻¹ * e⁻¹ with hcc
  have hccF : cc ∈ F := by
    have := hN.conj_mem _ (F.mul_mem hf0 (F.inv_mem y.2)) e
    rw [hcc]; simpa [mul_assoc] using this
  refine ⟨⟨cc * fi, F.mul_mem hccF fi.2⟩, ?_⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', hz'e⟩ := inc2 z hz
    refine ⟨z', hz', ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hz'e ⊢
    have key : w * (z : E) * w⁻¹ = cc * (e * ((y : E) * z * (y : E)⁻¹) * e⁻¹) * cc⁻¹ := by
      rw [hcc]; group
    rw [key, hz'e]
    group
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', hz'e⟩ := inc1 z hz
    refine ⟨z', hz', ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at hz'e ⊢
    have key : (fi : E) * z * (fi : E)⁻¹ = e * ((y : E) * z' * (y : E)⁻¹) * e⁻¹ := by
      rw [← hz'e]; group
    have key2 : cc * fi * (z : E) * (cc * fi)⁻¹ = cc * ((fi : E) * z * (fi : E)⁻¹) * cc⁻¹ := by group
    rw [key2, key, hcc]
    group

end HR
end G
end PadicSections
