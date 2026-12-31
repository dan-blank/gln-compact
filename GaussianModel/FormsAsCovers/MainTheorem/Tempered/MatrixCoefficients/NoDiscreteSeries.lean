import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BigCell
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Topology Set Real MeasureTheory
open Newton (invertibles wirtingerDeriv tw)
open Capelli (Mat Weights leftFunDerivation traceless less_apply)
open Complex (I)
open Matrix (of)
open scoped ComplexConjugate

variable {n N : ℕ} {κ ι : Type} {r r' d : ℝ} {F G : κ → Weights 2} {f : Weights 2} {g v : Mat 2}

@[simp] theorem weights_neg (f : Weights n) (g) : (-f) g = -f g := rfl

variable {c : Bool → ℂ}

end FormsAsCovers.Summit.Tempered.Coef
