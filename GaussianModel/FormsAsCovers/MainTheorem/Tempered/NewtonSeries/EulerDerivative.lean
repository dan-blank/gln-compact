import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Newton MeasureTheory Filter Topology
open Tail (Soft)
open scoped ContDiff

variable {n : ℕ} {B : FormOperator n} {T T' U U' : ℝ → FormOperator n} {R : ℝ} {c : ℤ}

namespace IsEuler

variable (h : IsEuler T T')
include h

theorem congr (a : ∀ R > 0, U R = T R) (b : ∀ R > 0, U' R = T' R) : IsEuler U U' := fun W x R p =>
  b R p ▸ (h W x R p).congr_of_eventuallyEq ((lt_mem_nhds p).mono fun R p => congr($(a R p) W x))

theorem add (k : IsEuler U U') : IsEuler (T + U) (T' + U') := fun W x R p => ((h W x R p).add (k W x R p)).congr_deriv (smul_add ..).symm

theorem right (B : FormOperator n) : IsEuler (T · * B) (T' · * B) := fun W => h (B W)

theorem pow (j : ℕ) : IsEuler (fun R => (R : ℂ) ^ j • T R) fun R => (R : ℂ) ^ j • ((j : ℂ) • T R + T' R) := fun W x R p => by
  refine ((hasDerivAt_pow j (R : ℂ)).comp_ofReal.fun_smul (h W x R p)).congr_deriv ?_
  have := Complex.ofReal_ne_zero.2 p.ne'
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Forms.smul_apply, Forms.add_apply, ← Complex.coe_smul]
  cases j <;> push_cast <;> match_scalars <;> field_simp <;> ring

end IsEuler

def _root_.FormsAsCovers.Infinity.Newton.Bump.euler (φ : Bump n) : Bump n :=
  ⟨fun v => -(Module.finrank ℝ (Flat n) * φ v + fderiv ℝ φ v v), ((contDiff_const.mul φ.smooth).add ((φ.smooth.fderiv_right (by simp)).clm_apply contDiff_id)).neg,
    (φ.compact.mul_left.add ((φ.compact.fderiv ℝ).mono (f' := fun v => fderiv ℝ φ v v) fun v => mt fun h => by simp [h])).neg⟩

end FormsAsCovers.Summit.Tempered
