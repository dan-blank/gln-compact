import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Newton MeasureTheory
open scoped ContDiff

variable {k : ℕ} {κ X : Type} [NormedAddCommGroup X] {φ : (Fin (k + 1) → ℂ) → ℂ}

structure IsBump (φ : (Fin (k + 1) → ℂ) → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

namespace IsBump

variable (h : IsBump φ) {f : (Fin (k + 1) → ℂ) → ℂ}
include h

theorem integrable (c : Continuous f) : Integrable fun w => φ w * f w := (h.smooth.continuous.mul c).integrable_of_hasCompactSupport h.compact.mul_right

def kernel : Kernel (k + 1) (Fin (k + 1) → ℂ) :=
  ⟨volume, φ, fun w => w ∘ Sum.elim id id, inferInstance, h.smooth.continuous.integrable_of_hasCompactSupport h.compact, by fun_prop,
    h.compact.isBounded.exists_norm_le.imp fun _ l w ne => (pi_norm_comp_le ..).trans (l w (subset_tsupport _ ne))⟩

section

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] {U : Set X} {F : X → (Fin (k + 1) → ℂ) → ℂ} {x : X} (o : IsOpen U)
  (s : ∀ z : X × _, z.1 ∈ U → ContDiffAt ℝ ∞ (fun z => F z.1 z.2) z) (m : x ∈ U)
include s m

include o

theorem param : ContDiffAt ℝ ∞ (fun y => ∫ w, φ w * F y w) x ∧ ∀ v, fderiv ℝ (fun y => ∫ w, φ w * F y w) x v = ∫ w, φ w * fderiv ℝ (F · w) x v := by
  have smooth (z : X × Flat (k + 1)) (m : z.1 ∈ U) : ContDiffAt ℝ ∞ (fun z : X × Flat (k + 1) => F z.1 fun i => z.2 (.inl i)) z :=
    (s (z.1, fun i => z.2 (.inl i)) m).comp (f := fun z : X × Flat (k + 1) => (z.1, fun i => z.2 (.inl i))) z (by fun_prop)
  refine ⟨h.kernel.contDiffAt_integral o smooth m, fun v => ((h.kernel.deriv_integral o smooth m).2 v).trans (integral_congr_ae (.of_forall fun w => congrArg (φ w * ·) ?_))⟩
  exact congr($((((smooth (x, h.kernel.pos w) m).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (h.kernel.pos w))).fderiv) v).symm

end

end IsBump

end Mean

namespace Kernels

open Infinity Newton MeasureTheory Mean
open scoped ContDiff

variable {k : ℕ} {κ ι : Type} {φ : κ → (Fin (k + 1) → ℂ) → ℂ} (h : Kernels φ)
include h

theorem comp (j : ι → κ) : Kernels fun i => φ (j i) := ⟨h.support.imp fun _ s _ => s _, h.bdd.reindex j⟩

theorem mul {f : _ → ℂ} (s : ContDiff ℝ ∞ f) : Kernels fun i w => f w * φ i w :=
  ⟨h.support.imp fun _ s i w ne => s i w (right_ne_zero_of_mul ne), (Thom.Bdd.const isOpen_univ fun _ _ => s.contDiffAt).smul h.bdd⟩

end FormsAsCovers.Summit.Tempered.Kernels
