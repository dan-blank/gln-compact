import GaussianModel.QuaternionForms.ModularCurves.CuspForms.Periods

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter Function Complex
open UpperHalfPlane hiding I
open scoped Real

variable {N p q : ℕ} {f : ℍ → ℂ} {c : ℕ → ℂ}

def nome (τ : ℍ) : ℂ := Periodic.qParam 1 τ

def HasCoef (f : ℍ → ℂ) (c : ℕ → ℂ) : Prop := ∀ τ, HasSum (fun n => c n * nome τ ^ n) (f τ)

def coef (f : ℍ → ℂ) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

theorem HasCoef.eq [NeZero N] (h : HasCoef f c) (hf : f ∈ cusp N) : c = coef f :=
  funext (ModularFormClass.qExpansion_coeff_unique (f := toCuspForm hf) one_pos (by simp) h)

theorem coe_up (hp : 0 < p) (τ : ℍ) : ((gl (heckeMatrix p none) • τ : ℍ) : ℂ) = p * τ := by
  rw [coe_act (by simpa)]; simp [heckeMatrix, den]

theorem nome_heckeMatrix_smul (hp : 0 < p) (τ : ℍ) : nome (gl (heckeMatrix p none) • τ) = nome τ ^ p := by
  simp only [nome, Periodic.qParam, coe_up hp, ← exp_nat_mul]
  congr 1; ring

theorem up_apply (τ : ℍ) : up p f τ = p * f (gl (heckeMatrix p none) • τ) := by simp [sl_apply, den, heckeMatrix, mul_comm]

theorem HasCoef.up (h : HasCoef f c) (hp : 0 < p) : HasCoef (up p f) fun n => if p ∣ n then p * c (n / p) else 0 := fun τ => by
  refine ((mul_right_injective₀ hp.ne').hasSum_iff fun n hn => ?_).1 ?_
  · simp [show ¬ p ∣ n from fun ⟨k, e⟩ => hn ⟨k, e.symm⟩]
  · simpa [comp_def, hp.ne', nome_heckeMatrix_smul hp, up_apply, pow_mul, mul_assoc] using (h (gl (heckeMatrix p none) • τ)).mul_left (p : ℂ)

theorem HasCoef.down (h : HasCoef f c) (hp : 0 < p) : HasCoef (∑ b, sl (heckeMatrix p (some b)) f) fun n => c (p * n) := fun τ => by
  have h0 : (p : ℂ) ≠ 0 := mod_cast hp.ne'
  have hζ := isPrimitiveRoot_exp p hp.ne'
  have e (b : Fin p) : nome (gl (heckeMatrix p (some b)) • τ) = exp (2 * π * I * τ / p) * exp (2 * π * I / p) ^ b.1 := by
    rw [nome, coe_act (by simpa), Periodic.qParam, ← exp_nat_mul, ← exp_add]
    congr 1; simp [heckeMatrix, den]; ring
  have hw : exp (2 * π * I * τ / p) ^ p = nome τ := by simp [← exp_nat_mul, nome, Periodic.qParam, mul_div_cancel₀ _ h0]
  generalize exp (2 * π * I / p) = ζ, exp (2 * π * I * τ / p) = w at *
  have k : HasSum (fun n => c n * w ^ n * (∑ b : Fin p, (ζ ^ n) ^ b.1) / p) ((∑ b, sl (heckeMatrix p (some b)) f) τ) := by
    convert hasSum_sum (s := .univ) fun b _ => (h (gl (heckeMatrix p (some b)) • τ)).div_const p using 1
    · ext n; simp only [e, Finset.mul_sum, Finset.sum_div]; congr! 1; ring
    · simp [sl_apply, den, heckeMatrix, sq, div_eq_mul_inv, h0]
  rw [← (mul_right_injective₀ hp.ne').hasSum_iff] at k
  · simpa [comp_def, pow_mul, hw, hζ.pow_eq_one, h0] using k
  · intro n hn
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq fun h => hn (((hζ.pow_eq_one_iff_dvd n).1 h).imp fun _ => .symm), pow_right_comm, hζ.pow_eq_one]
    simp

def heckeSeq (N q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ := c (q * n) + if q ∣ n then (if q ∣ N then 0 else q : ℂ) * c (n / q) else 0

end QuaternionForms.Modular.Forms
