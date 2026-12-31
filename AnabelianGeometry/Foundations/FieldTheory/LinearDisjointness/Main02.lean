import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData
import AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicSubfield
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pointField_mono₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {F F' : IntermediateField K Ω} (h : F ≤ F') (V : C.CurvePlace₂) : C.ptF F V ≤ C.ptF F' V := by
  unfold Cv.ptF
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, hV, rfl⟩)
  · exact IntermediateField.subset_adjoin K _ (Or.inl (h hx))
  · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨f, FL_le_FL_of_le₂ C h hf, hV, rfl⟩)

theorem le_pointField₄ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (F : IntermediateField K Ω) (V : C.CurvePlace₂) : F ≤ C.ptF F V :=
  fun _ hx => IntermediateField.subset_adjoin K _ (Or.inl hx)

end PadicSections.G.Mv
