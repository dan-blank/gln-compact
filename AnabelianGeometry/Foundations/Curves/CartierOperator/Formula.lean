import Mathlib
import AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical Finset

namespace PadicSections.G.CartierSumValues

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem cartier_sum_pow_char_mul_pow {p : ℕ} (hp : p.Prime) [CharP C.F p] (Δ : CoordinateDerivation₂ C)
    (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (hsl : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h)
    (hz : ∀ h : C.F, Δ.CartierOperator p h = 0 ↔ ∃ f, h = Δ.dr f)
    (hfix : ∀ h : C.F, Δ.CartierOperator p h = h ↔ ∃ f ≠ 0, h = Δ.dl f) (g : ℕ → C.F) :
    Δ.CartierOperator p (∑ r ∈ range p, g r ^ p * Δ.t₀ ^ r) = g (p - 1) := by
  have hp0 : 0 < p := hp.pos
  have hca0 : Δ.CartierOperator p 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact (add_eq_left.1 this.symm)
  have hsum : ∀ (S : Finset ℕ) (F : ℕ → C.F), Δ.CartierOperator p (∑ r ∈ S, F r) = ∑ r ∈ S, Δ.CartierOperator p (F r) := by
    intro S F
    induction S using Finset.induction_on with
    | empty => simpa using hca0
    | insert x S hx ih => rw [sum_insert hx, sum_insert hx, hadd, ih]
  have ht0 : Δ.t₀ ≠ 0 := by
    intro h; have := Δ.h₁; rw [h, map_zero] at this; exact zero_ne_one this
  have hlow : ∀ r, r + 1 < p → Δ.CartierOperator p (Δ.t₀ ^ r) = 0 := by
    intro r hr
    rw [hz]
    have hne : ((r + 1 : ℕ) : C.F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff C.F p]
      intro hd; exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    refine ⟨((r + 1 : ℕ) : C.F)⁻¹ * Δ.t₀ ^ (r + 1), ?_⟩
    rw [Derivation.leibniz, Derivation.leibniz_pow, Δ.h₁]
    have hc : Δ.dr (((r + 1 : ℕ) : C.F)⁻¹) = 0 := by
      have : (((r + 1 : ℕ) : C.F)⁻¹) = algebraMap Ω C.F (((r + 1 : ℕ) : Ω)⁻¹) := by
        rw [map_inv₀, map_natCast]
      rw [this, Derivation.map_algebraMap]
    rw [hc, smul_zero, add_zero, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, mul_one,
      Nat.add_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have htop : Δ.CartierOperator p (Δ.t₀ ^ (p - 1)) = 1 := by
    have e : Δ.t₀ ^ (p - 1) = Δ.t₀ ^ p * Δ.t₀⁻¹ := by
      have : p = (p - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ, mul_assoc, mul_inv_cancel₀ ht0, mul_one]
    have hi : Δ.CartierOperator p Δ.t₀⁻¹ = Δ.t₀⁻¹ := by
      rw [hfix]; refine ⟨Δ.t₀, ht0, ?_⟩
      simp only [CoordinateDerivation₂.dl, Δ.h₁, one_div]
    rw [e, hsl, hi, mul_inv_cancel₀ ht0]
  rw [hsum]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [hsl, htop, mul_one]
  · intro r hr hne
    rw [hsl, hlow r (by have := Finset.mem_range.1 hr; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end PadicSections.G.CartierSumValues
