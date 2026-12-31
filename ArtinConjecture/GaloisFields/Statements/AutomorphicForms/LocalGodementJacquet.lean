import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutZ
open LocalCorrespondence
variable {x : LF} {n : ℕ}
instance instMeasurableSpaceG_artinConjecture : MeasurableSpace (x.G n) := borel _
def godementJacquetZeta₂ (μ : Measure (x.G n)) (φ : (Fin n → Fin n → x.K) → ℂ) (f : x.G n → ℂ) (s : ℂ) : ℂ :=
  ∫ g, φ g.val * f g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) ∂μ
def godementJacquetFourier (D : Ms x) (φ : (Fin n → Fin n → x.K) → ℂ) (u : Fin n → Fin n → x.K) : ℂ :=
  ∫ l, φ l * (D.ψ (Matrix.trace (Matrix.of u * Matrix.of l)) : ℂ) ∂Measure.pi fun _ => Measure.pi fun _ => D.dx
end ArtinGalois.AutZ
