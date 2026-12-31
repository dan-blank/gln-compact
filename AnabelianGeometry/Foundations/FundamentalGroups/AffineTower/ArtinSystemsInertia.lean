import Mathlib
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Defs
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.LiftStatement
import AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.FixedElements
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.FrobeniusPower
import AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.OpenSubgroups

noncomputable section

namespace PadicSections
namespace G
namespace ArtinFrobeniusInertia

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

variable {K : Type} [Field K] {p : ℕ}

theorem inert_of_fr {g g' : HE.GK K} {u : ValuationSubring (HE.Cl K)} {m : ℕ} (hg : HE.Fr p g u m)
    (hg' : HE.Fr p g' u m) : HE.InertAt (g⁻¹ * g') u := by
  have hinv : ∀ a, g⁻¹ a ∈ u ↔ a ∈ u := fun a => by
    rw [← hg.2.1 (g⁻¹ a), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hmem : ∀ a, (g⁻¹ * g') a ∈ u ↔ a ∈ u := fun a => by
    rw [AlgEquiv.mul_apply, hinv, hg'.2.1]
  refine ⟨hmem, fun a ha => ?_⟩
  set b := (g⁻¹ * g') a - a with hbdef
  have hbu : b ∈ u := u.sub_mem ((hmem a).2 ha) ha
  have hgb : u.valuation (g b) < 1 := by
    have e : g b = (g' a - a ^ (p ^ m)) - (g a - a ^ (p ^ m)) := by
      rw [hbdef, map_sub, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hg'.2.2 a ha) (hg.2.2 a ha))
  by_contra hlt
  have hb1 : u.valuation b = 1 := le_antisymm ((u.valuation_le_one_iff b).2 hbu) (not_lt.1 hlt)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have hbinv : b⁻¹ ∈ u := (u.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
  have hgbinv : u.valuation (g b⁻¹) ≤ 1 := (u.valuation_le_one_iff _).2 ((hg.2.1 _).2 hbinv)
  have h1 : u.valuation (g b) * u.valuation (g b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb0, map_one, map_one]
  have h2 : u.valuation (g b) * u.valuation (g b⁻¹) < 1 :=
    (mul_le_of_le_one_right' hgbinv).trans_lt hgb
  rw [h1] at h2
  exact lt_irrefl _ h2

end ArtinFrobeniusInertia

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap ArtinFrobeniusInertia

end G
end PadicSections
