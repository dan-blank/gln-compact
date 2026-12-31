import ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalAveraging
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.LatticeAveraging
import ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.EllipticWhittakerLocal

section loc
variable {x : LocalCorrespondence.LF}
def unitriangularOfEntries {n : ℕ} (b : QL.Tri n → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0
end loc

def HaarMeasureUnipotentDisintegration : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n : ℕ) (μ : Measure (x.G n)), μ.IsHaarMeasure →
  ∃ c : ℝ, 0 < c ∧ ∀ f : x.G n → ℂ, IsLocallyConstant f → HasCompactSupport f →
    ∫ g, f g ∂μ = (c : ℂ) * LocalCorrespondence.iwasawaIntegral₂ D fun a : x.G n =>
      ∫ b : QL.Tri n → x.K, LocalCorrespondence.ev f (unitriangularOfEntries b * a.val) ∂Measure.pi fun _ => D.dx

end ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging
