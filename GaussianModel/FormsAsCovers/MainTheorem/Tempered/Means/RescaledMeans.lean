import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.FirstBound
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.TestFunctionIntegrals
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity MeasureTheory Finset
open Newton (wirtingerDeriv tw invertibles)
open Capelli (Mat Weights leftDer leftFunDerivation envelope)
open Matrix (of)
open scoped ContDiff Classical

variable {n k N : ℕ} {κ : Type} {φ : (Fin (k + 1) → ℂ) → ℂ} {g : Mat (k + 2)} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ}

def shear (w : Fin (k + 1) → ℂ) (g : Mat (k + 2)) : Mat (k + 2) := fun i j => g i j + (if i = 0 then 1 else 0) * ∑ a, w a * g a.succ j

theorem of_shear (w) (g : Mat (k + 2)) : of (shear w g) = unip w * of g := by
  rw [unip, add_mul, one_mul]; ext i j; simp [shear, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, Fin.sum_univ_succ (n := k + 1)]

theorem shear_mem (w) (m : g ∈ invertibles _) : shear w g ∈ invertibles _ := by simpa [invertibles, of_shear] using m

theorem smooth_shear (u : Weights (k + 2)) (z : Mat (k + 2) × _) (m : z.1 ∈ invertibles _) : ContDiffAt ℝ ∞ (fun z => u (shear z.2 z.1)) z :=
  ContDiffAt.comp (g := u) z (u.smooth (shear_mem _ m)) (by unfold shear; fun_prop)

theorem smooth_row (u : Weights (k + 2)) (m : g ∈ invertibles _) : ContDiff ℝ ∞ fun w => u (shear w g) :=
  contDiff_iff_contDiffAt.2 fun w => ContDiffAt.comp (g := u) w (u.smooth (shear_mem _ m)) (by unfold shear; fun_prop)

variable (φ) in
def lift : Module.End ℂ (Weights (k + 2)) := if h : IsBump φ then
  { toFun u := .of (fun g => ∫ w, φ w * u (shear w g)) fun _ m => (h.param (F := fun g w => u (shear w g)) Capelli.isOpen_det (smooth_shear u) m).1
    map_add' u v := Weights.ext fun g m => by
      rw [Weights.add_apply, Weights.of_apply m, Weights.of_apply m, Weights.of_apply m, ← integral_add (h.integrable (smooth_row u m).continuous)
        (h.integrable (smooth_row v m).continuous)]; simp [mul_add]
    map_smul' c u := Weights.ext fun g m => by
      rw [Weights.smul_apply, Weights.of_apply m, Weights.of_apply m, ← integral_const_mul]; simp [mul_left_comm] } else 0

variable {φ : κ → (Fin (k + 1) → ℂ) → ℂ}

def diag (x : Fin n → ℂ) : GL (Fin n) ℂ := ⟨.diagonal fun i => (x i).exp, .diagonal fun i => (x i).exp⁻¹, by simp, by simp⟩

def first (i : Fin (k + 2)) : ℝ := (if i = 0 then 1 else 0) - (k + 2 : ℝ)⁻¹

def stretch (s : ℂ) : Module.End ℂ (Weights (k + 2)) := Capelli.translate (diag (s * first ·)) 1

theorem stretch_apply (s) (u : Weights (k + 2)) (g) : stretch s u g = u fun i j => (s * first i).exp * g i j :=
  (translate_apply ..).trans (congrArg u (by ext; simp [diag]))

end FormsAsCovers.Summit.Tempered.Mean
