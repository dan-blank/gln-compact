import ForMathlib.Complex.Levi.Basic

open Complex Filter Topology
open scoped ComplexConjugate

section

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {f : V → W} {z : V}

theorem ContDiffAt.differentiableAt_fderiv (hf : ContDiffAt 𝕜 2 f z) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) z :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

theorem ContDiffAt.fderiv_directional (hf : ContDiffAt 𝕜 2 f z) (v w : V) :
    fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y w) z v = fderiv 𝕜 (fderiv 𝕜 f) z v w := by
  simp [fderiv_clm_apply hf.differentiableAt_fderiv]

theorem ContDiffAt.fderiv_fderiv_comp_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {g : X → V} {x : X} (hf : ContDiffAt 𝕜 2 f (g x)) (hg : ContDiffAt 𝕜 2 g x) (v w : X) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ g)) x v w = fderiv 𝕜 f (g x) (fderiv 𝕜 (fderiv 𝕜 g) x v w) +
      fderiv 𝕜 (fderiv 𝕜 f) (g x) (fderiv 𝕜 g x v) (fderiv 𝕜 g x w) := by
  have hchain : fderiv 𝕜 (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (fderiv 𝕜 f ∘ g) y ∘L fderiv 𝕜 g y := by
    filter_upwards [hg.continuousAt.eventually (hf.eventually (by simp)),
      hg.eventually (by simp)] with y hfy hgy
    exact fderiv_comp y (hfy.differentiableAt two_ne_zero) (hgy.differentiableAt two_ne_zero)
  have hdg := hg.differentiableAt two_ne_zero
  rw [hchain.fderiv_eq, fderiv_clm_comp (hf.differentiableAt_fderiv.comp x hdg)
    hg.differentiableAt_fderiv, fderiv_comp x hf.differentiableAt_fderiv hdg]
  simp

end

namespace SeveralVariables

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {φ ψ : E → ℝ} {z : E}

theorem leviFormDiag_congr (h : φ =ᶠ[𝓝 z] ψ) (v : E) : leviFormDiag φ z v = leviFormDiag ψ z v := by
  simp only [leviFormDiag, leviFormRe, h.fderiv.fderiv_eq]

@[simp] theorem leviFormDiag_const (c : ℝ) (z v : E) : leviFormDiag (fun _ ↦ c) z v = 0 := by
  simp [leviFormDiag, leviFormRe_apply]

theorem leviFormDiag_eq_iteratedFDeriv (φ : E → ℝ) (z v : E) :
    leviFormDiag φ z v =
      (iteratedFDeriv ℝ 2 φ z ![v, v] + iteratedFDeriv ℝ 2 φ z ![I • v, I • v]) / 4 := by
  simp [leviFormDiag, leviFormRe_apply, iteratedFDeriv_two_apply]

theorem leviFormDiag_add (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    leviFormDiag (fun y ↦ φ y + ψ y) z v = leviFormDiag φ z v + leviFormDiag ψ z v := by
  simp only [leviFormDiag_eq_iteratedFDeriv, fun_iteratedFDeriv_add_apply (i := 2) hφ hψ, add_apply]
  ring

theorem leviFormDiag_sub (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    leviFormDiag (fun y ↦ φ y - ψ y) z v = leviFormDiag φ z v - leviFormDiag ψ z v := by
  rw [eq_sub_iff_add_eq, ← leviFormDiag_add (hφ.sub hψ) hψ]
  simp only [sub_add_cancel]

theorem leviFormDiag_const_mul (c : ℝ) (φ : E → ℝ) (z v : E) :
    leviFormDiag (fun y ↦ c * φ y) z v = c * leviFormDiag φ z v := by
  change leviFormDiag (c • φ) z v = c * leviFormDiag φ z v
  simp only [leviFormDiag, leviFormRe_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul]
  ring

theorem leviFormDiag_comp_right [CompleteSpace E] {g : E' → E} {z : E'}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (hg : AnalyticAt ℂ g z) (v : E') :
    leviFormDiag (φ ∘ g) z v = leviFormDiag φ (g z) (fderiv ℂ g z v) := by
  replace hg : ContDiffAt ℂ 2 g z := hg.contDiffAt
  have first (u : E') : fderiv ℝ g z u = fderiv ℂ g z u := by
    simp [(hg.differentiableAt two_ne_zero).fderiv_restrictScalars ℝ]
  have second (u : E') : fderiv ℝ (fderiv ℝ g) z u u = fderiv ℂ (fderiv ℂ g) z u u := by
    simpa [iteratedFDeriv_two_apply] using
      congr($(hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ) (n := 2)) ![u, u]).symm
  have cancel : fderiv ℝ (fderiv ℝ g) z (I • v) (I • v) = -fderiv ℝ (fderiv ℝ g) z v v := by
    simp [second, smul_smul]
  simp only [leviFormDiag, leviFormRe_apply, hφ.fderiv_fderiv_comp_apply (hg.restrict_scalars ℝ),
    cancel, first, (fderiv ℂ g z).map_smul, map_neg]
  ring

theorem leviFormDiag_nonpos_of_isLocalMax (hφ : ContDiffAt ℝ 2 φ z) (h : IsLocalMax φ z) (v : E) :
    leviFormDiag φ z v ≤ 0 := by
  have second (w : E) : fderiv ℝ (fderiv ℝ φ) z w w ≤ 0 := by
    let line (t : ℝ) := z + t • w
    obtain ⟨smooth, max⟩ : ContDiffAt ℝ 2 φ (line 0) ∧ IsLocalMax φ (line 0) := by
      simpa [line] using ⟨hφ, h⟩
    have hf : ContDiffAt ℝ 2 (φ ∘ line) 0 := smooth.comp 0 (by fun_prop)
    have eq : deriv (deriv (φ ∘ line)) 0 = fderiv ℝ (fderiv ℝ φ) z w w := by
      simpa [line, h.fderiv_eq_zero, deriv_smul_const] using
        (hf.fderiv_directional 1 1).trans (smooth.fderiv_fderiv_comp_apply (by fun_prop) 1 1)
    replace max : IsLocalMax (φ ∘ line) 0 := max.comp_continuous (by fun_prop)
    by_contra! pos
    have constant : φ ∘ line =ᶠ[𝓝 0] fun _ ↦ φ (line 0) := EventuallyLE.antisymm max
      (isLocalMin_of_deriv_deriv_pos (pos.trans_eq eq.symm) max.deriv_eq_zero hf.continuousAt)
    simp [← eq, constant.deriv.deriv_eq] at pos
  rw [leviFormDiag, leviFormRe_apply]
  linarith [second v, second (I • v)]

theorem leviFormDiag_le_leviFormDiag_of_eventuallyLE (hφ : ContDiffAt ℝ 2 φ z)
    (hψ : ContDiffAt ℝ 2 ψ z)
    (hle : φ ≤ᶠ[𝓝 z] ψ) (heq : φ z = ψ z) (v : E) : leviFormDiag φ z v ≤ leviFormDiag ψ z v := by
  have max : IsLocalMax (fun y ↦ φ y - ψ y) z := hle.mono fun y hy ↦ by simpa [heq] using hy
  rw [← sub_nonpos, ← leviFormDiag_sub hφ hψ]
  exact leviFormDiag_nonpos_of_isLocalMax (hφ.sub hψ) max v

end SeveralVariables
