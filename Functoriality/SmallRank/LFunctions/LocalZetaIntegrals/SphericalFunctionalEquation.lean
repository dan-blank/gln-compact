import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.TrilinearForm
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Functoriality.SmallRank.LFunctions.LocalFactors.TubeRationality
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.SphericalLaurentFactors
open AdelicSymplecticBasics
open LocalZetaIntegrals
section alg
variable {σ : Type} [Fintype σ] {q : ℝ}
theorem lq (hq : 1 < q) (i : σ) (k : ℤ) (c : ℂ) {g : (σ → ℂ) → ℂ} (h : ∀ z, g z = k * z i + c) :
    Laurent q fun z => (q : ℂ) ^ g z := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans hq).ne'
  have := (LC.laurent_zpow (by simpa using Laurent.poly (q := q) (MvPolynomial.X i)) (Laurent.inv_var hq i) k).mul
    (Laurent.const ((q : ℂ) ^ c))
  convert this using 2 with z
  rw [h, Complex.cpow_add _ _ q0, powerPoint, Complex.cpow_int_mul]
theorem lpoly {G : (σ → ℂ) → ℂ} (h : Laurent q G) (P : Polynomial ℂ) : Laurent q fun z => P.eval (G z) := by
  induction P using Polynomial.induction_on' with
  | add p p' h h' => simpa using h.add h'
  | monomial k a => simpa using (Laurent.const a).mul (h.pow k)
theorem nonzeroOnDiagonalLines_polynomial_eval (hq : 1 < q) {P : Polynomial ℂ} (hP : P.eval 0 = 1) {g : (σ → ℂ) → ℂ}
    (h : ∀ (z₀ : σ → ℂ) w, ∃ s : ℂ, g (fun i => z₀ i + s) = w) : NonzeroOnDiagonalLines fun z => P.eval ((q : ℂ) ^ g z) := by
  intro z₀
  have : Polynomial.X * P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun e => by simp [e] at hP
  obtain ⟨x, hx⟩ : ∃ x, (Polynomial.X * P).eval x ≠ 0 := by
    by_contra hc
    exact this (Polynomial.funext fun x => by simpa using not_not.1 (not_exists.1 hc x))
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hx
  obtain ⟨w, hw⟩ := q_surj hq hx.1
  obtain ⟨s, hs⟩ := h z₀ w
  exact ⟨s, by beta_reduce; rw [hs, hw]; exact hx.2⟩
end alg
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {Λ : 𝔣.Lam} {θ : ℝ} {χ : 𝔣.Z}
theorem one_sub_ne {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h; simp at h
end SymplecticTransfer.SphericalLaurentFactors
