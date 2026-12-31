import ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements

def mA {k : Type} [Field k] [NumberField k] (e : Dat k → ℂ) (A : ℝ) (x : Dat k) : ℂ :=
  -(e x) * Set.indicator {y | ‖e y‖ ≤ A} (fun _ => (1 : ℂ)) x

lemma BM_mA_of_measurable {k : Type} [Field k] [NumberField k] {e : Dat k → ℂ} (he : Measurable e) (A : ℝ) : IsBoundedMeasurable₃ (mA e A) := by
  refine ⟨he.neg.mul (measurable_const.indicator (measurableSet_le he.norm measurable_const)), max A 0, fun x => ?_⟩
  unfold mA
  by_cases h : ‖e x‖ ≤ A
  · simp [h]
  · simp [Set.indicator_of_notMem (show x ∉ {y | ‖e y‖ ≤ A} from h)]

end ArtinGaloisProofs.CapelliSmoothing
