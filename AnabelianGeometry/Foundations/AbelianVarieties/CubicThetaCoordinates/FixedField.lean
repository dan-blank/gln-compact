import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13
import AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PurelyInseparableBound
import AnabelianGeometry.Foundations.Curves.GenericTuples.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem lift_fixes_rational_functions {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (σ : Ω ≃ₐ[K] Ω) (L : IntermediateField K Ω) (hσL : ∀ c ∈ L, σ c = c) :
    ∀ f ∈ C.FunctionSubfieldOver L, (C.lift σ).σ f = f := by
  have hσ := hC.2.2.2.2.2.2.1 σ
  have hle : C.FunctionSubfieldOver L ≤ RingHom.eqLocusField ((C.lift σ).σ : C.F →+* C.F) (RingHom.id C.F) := by
    unfold Cv.FunctionSubfieldOver
    rw [Subfield.closure_le]
    rintro f (hf | ⟨a, ha, rfl⟩)
    · exact hσ.2 f hf
    · show (C.lift σ).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
      rw [hσ.1 a, hσL a ha]
  intro f hf
  exact hle hf

end PadicSections.G.Mv
