import Mathlib

namespace AbsoluteGrothendieck.GaussFields.H0

open Polynomial

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def normAbsoluteValue (K : Type*) [NormedField K] : AbsoluteValue K ℝ :=
  IsAbsoluteValue.toAbsoluteValue (norm : K → ℝ)

theorem normAbsoluteValue_apply₂ (a : K) : normAbsoluteValue K a = ‖a‖ := rfl

theorem isNonarchimedean_normAbsoluteValue : IsNonarchimedean (normAbsoluteValue K) := fun a b => by
  simp only [normAbsoluteValue_apply₂]; exact IsUltrametricDist.norm_add_le_max a b

theorem gaussNorm_le_one_iff_norm_coeff_le_one (P : K[X]) :
    P.gaussNorm (normAbsoluteValue K) 1 ≤ 1 ↔ ∀ i, ‖P.coeff i‖ ≤ 1 := by
  constructor
  · intro h i
    have := le_gaussNorm (normAbsoluteValue K) P (zero_le_one) i
    simp only [one_pow, mul_one, normAbsoluteValue_apply₂] at this
    exact this.trans h
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_gaussNorm (normAbsoluteValue K) 1 P
    rw [hi, one_pow, mul_one, normAbsoluteValue_apply₂]
    exact h i

theorem one_le_gaussNorm_of_monic {P : K[X]} (hP : P.Monic) : 1 ≤ P.gaussNorm (normAbsoluteValue K) 1 := by
  have := le_gaussNorm (normAbsoluteValue K) P (zero_le_one) P.natDegree
  simpa [normAbsoluteValue_apply₂, hP.coeff_natDegree] using this

theorem gaussDiv_aux (F P G : K[X]) (hP : P.Monic) (hG : G.Monic)
    (hF : ∀ i, ‖F.coeff i‖ ≤ 1) (hFPG : F = P * G) :
    (∀ i, ‖P.coeff i‖ ≤ 1) ∧ (∀ i, ‖G.coeff i‖ ≤ 1) := by
  have hmul := gaussNorm_mul (isNonarchimedean_normAbsoluteValue (K := K)) (zero_lt_one) P G
  rw [← hFPG] at hmul
  have h1 := (gaussNorm_le_one_iff_norm_coeff_le_one F).2 hF
  have hp1 := one_le_gaussNorm_of_monic hP
  have hg1 := one_le_gaussNorm_of_monic hG
  refine ⟨(gaussNorm_le_one_iff_norm_coeff_le_one P).1 ?_, (gaussNorm_le_one_iff_norm_coeff_le_one G).1 ?_⟩
  · nlinarith
  · nlinarith

end

end AbsoluteGrothendieck.GaussFields.H0
