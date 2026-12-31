import GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.RightDerivatives
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change
open FormsAsCovers.Infinity.True.ResonantSeries
open Capelli (Mat Weights IsOrbit Takes HasCharacter leftDer envelope)
open Newton (invertibles times wirtingerDeriv tw)
open Tail (shiftW commute_apply)
open scoped Classical MatrixGroups ContDiff

variable {n k N : ℕ} {K : ℕ} {b : Mat n → ℂ} {σ : ℝ} {D : Module.End ℂ (Weights n)}

variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : GL (Fin (k + 2)) ℂ ≃ₜ* GL (Fin (k + 2)) (mixedEmbedding.mixedSpace E)}
  (e : ∀ w g a b, (ι g a b).2 w = g a b) (ne : N ≠ 0) {φ : GA (k + 2) E → ℂ} (h : IsBelow ι σ φ) (cusp : IsCuspFormOfLevel N φ)

def scaled (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)) (x : GA n E) (a : ℕ) (γ : SL(n, ℂ)) : Module.End ℂ (Weights n) :=
  (((Newton.heightOn ι x (γ · ·))⁻¹ ^ a : ℝ) : ℂ)⁻¹ • Capelli.translate 1 γ.toGL

include e ne h cusp

end FormsAsCovers.Summit.Tempered.Series
