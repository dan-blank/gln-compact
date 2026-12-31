import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part09
import AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PlaceValueUniformizer

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem unif_ne (C : Cv K Ω) (V : C.CurvePlace₂) (t : C.F) (ht : B.IsUnif V t) : V.1.valuation t ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ V.1 := by
    by_contra h; push Not at h; exact V.2.2 (eq_top_iff.mpr (fun a _ => h a))
  have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ V.1.zero_mem)
  have hv : ¬ V.1.valuation a ≤ 1 := fun h => ha ((V.1.valuation_le_one_iff a).mp h)
  have hv' : 1 < V.1.valuation a := lt_of_not_ge hv
  have hva : V.1.valuation a ≠ 0 := by rw [Ne, map_eq_zero]; exact ha0
  have hinv : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv'
  have hle := ht.2 a⁻¹ hinv
  intro h0
  rw [h0, le_zero_iff, map_inv₀, inv_eq_zero] at hle
  exact hva hle

end PlaceValueUniformizer

end PadicSections.G.Mv
