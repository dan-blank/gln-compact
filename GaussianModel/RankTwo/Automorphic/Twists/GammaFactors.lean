import GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import GaussianModel.Foundations.Hecke.LFunctions.Growth

noncomputable section
namespace Automorphic.Twists
open Complex Set Filter GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open scoped Real
variable {z w s μ : ℂ}

structure LogGamma where
  (g D : ℂ → ℂ) (C : ℕ)
  eq {z : ℂ} : 0 < z.re → Gammaℝ z = exp (g z)
  deriv {z : ℂ} : 0 < z.re → HasDerivAt g (D z) z
  le {z : ℂ} {R : ℝ} : 1 / 2 ≤ z.re → 2 ≤ R → ‖z‖ ≤ R → ‖D z‖ ≤ 36 * C * R.log + C
  sub {z w : ℂ} {x : ℝ} : 0 < x → 1 + x ≤ z.re → 1 + x ≤ w.re → ‖D w - D z‖ ≤ C / x * ‖w - z‖

instance : Nonempty LogGamma := by
  obtain ⟨a, d, B, A, m, b, e⟩ := gamma_mem (κ := 0) le_rfl
  obtain ⟨C, c⟩ := exists_nat_ge (max d ‖B‖)
  replace b ξ := (b ξ).trans (le_of_max_le_left c)
  exact ⟨fun s => arch k0 a s + B * s + A, fun s => arch k1 a s + B, C, fun p => by simpa using e _ p,
    fun p => ((hasDerivAt_archimedean_k0 m b p).add (hasDerivAt_const_mul B)).add_const A,
    fun p t l => norm_add_le_of_le (Conductor.norm_arch_le_mul_log m b p t l) (le_of_max_le_right c),
    fun p => (convex_halfSpace_re_ge _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s h => ((hasDerivAt_archimedean_k1 m b (by linarith [h.out])).add_const B).hasDerivWithinAt)
      fun s h => (norm_archimedean_k2_le b (by linarith [h.out])).trans (by gcongr; linarith [h.out])⟩

namespace LogGamma
variable (G : LogGamma)

theorem step (p : 0 < z.re) : G.D (z + 2) = G.D z + z⁻¹ := by
  have d {z : ℂ} (p : 0 < z.re) : HasDerivAt Gammaℝ (Gammaℝ z * G.D z) z :=
    G.eq p ▸ (G.deriv p).cexp.congr_of_eventuallyEq (((GaussianFoundations.HeckeCharacters₂.isOpen_re 0).eventually_mem p).mono fun _ => G.eq)
  have n := ne_zero_of_re_pos p
  have e := ((d (z := z + 2) (by simp; linarith)).comp_add_const z 2).unique
    (((((d p).fun_mul (hasDerivAt_id' z)).div_const 2).div_const (π : ℂ)).congr_of_eventuallyEq ((eventually_ne_nhds n).mono fun _ => Gammaℝ_add_two))
  have := Gammaℝ_ne_zero_of_re_pos p
  rw [Gammaℝ_add_two n] at e
  field_simp at e ⊢; linear_combination e

end LogGamma

variable {ι : Type} [Fintype ι] {r : ℝ} {ν : ι → ℂ}

def gamma (r : ℝ) (ν : ι → ℂ) (s : ℂ) : ℂ := exp (r * s) * ∏ i, Gammaℝ (s + ν i)

def ratio (r : ℝ) (ν : ι → ℂ) (s : ℂ) : ℂ := conj (gamma r ν (1 - conj s)) * (gamma r ν s)⁻¹

end Automorphic.Twists
