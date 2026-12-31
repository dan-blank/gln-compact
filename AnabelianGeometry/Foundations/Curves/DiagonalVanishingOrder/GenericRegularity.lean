import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.ZeroSection
import AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem mem_place_of_genericPoint {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) : f ∈ P.1 := by
  by_contra hfP
  have hi : f⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem f).resolve_left hfP
  have hlt : P.1.valuation f⁻¹ < 1 := by
    have h1 : 1 < P.1.valuation f := by
      rw [← not_le, P.1.valuation_le_one_iff]; exact hfP
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  by_cases hc : f⁻¹ ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, -, hc⟩ := hc
    apply hfP
    have : f = algebraMap Ω C.F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [this]; exact P.2.1 _
  · exact hP f⁻¹ (inv_mem hf) hc ⟨hi, 0, L.zero_mem, by simpa using hlt⟩

end PadicSections.G
