import GaussianModel.MaassForms.Lamination.Tree.LinearForms
noncomputable section
namespace Maass.Lamination
open Adelic Set Real Lamination.Tree
variable {ℓ : ℕ} [Fact ℓ.Prime] {α γ : RationalGLUnitDet ℓ} {p : Bool} {x : ℂ_[ℓ]}

theorem field_eq_zero_iff (h : x ∈ 𝔥 ℓ) : field α x = 0 ↔ α • x = x := by rw [field_eq h, mul_eq_zero_iff_right (denom_ne_zero α h), sub_eq_zero, eq_comm]

namespace Tree
variable {a b c d : ℂ_[ℓ]}

theorem linear_eq_zero {a b : ℚ} (h : x ∈ 𝔥 ℓ) (e : a * x + b = 0) : a = 0 ∧ b = 0 := by
  obtain rfl : a = 0 := by simpa [e, ← le_div_iff₀ (mem_𝔥.1 h)] using mul_im_le x a b
  simpa using e

theorem rat_eq_one_of (c : α.1 1 0 = 0) (d : α.1 1 1 - α.1 0 0 = 0) (b : -α.1 0 1 = 0) : rat α = 1 :=
  rat_eq_one.2 ⟨α.1 0 0, Matrix.ext (by simp_all [sub_eq_zero])⟩

structure Factors (α : RationalGLUnitDet ℓ) (a b c d : ℂ_[ℓ]) : Prop where
  two : (α.1 1 0 : ℚ) = a * c
  one : (α.1 1 1 : ℚ) - (α.1 0 0 : ℚ) = a * d + b * c
  zero : (α.1 0 1 : ℚ) = -(b * d)

theorem exists_factors (α : RationalGLUnitDet ℓ) : ∃ a b c d, Factors α a b c d := by
  obtain e | n := eq_or_ne (α.1 1 0 : ℂ_[ℓ]) 0
  · exact ⟨0, 1, (α.1 1 1 : ℚ) - (α.1 0 0 : ℚ), -(α.1 0 1 : ℚ), by simp [e], by simp, by simp⟩
  obtain ⟨x, e⟩ := exists_quadratic_eq_zero (b := ((α.1 1 1 : ℚ) - (α.1 0 0 : ℚ) : ℂ_[ℓ])) (c := -(α.1 0 1 : ℚ)) n (IsAlgClosed.exists_eq_mul_self _)
  exact ⟨1, -x, (α.1 1 0 : ℚ), (α.1 1 0 : ℚ) * x + (α.1 1 1 : ℚ) - (α.1 0 0 : ℚ), by ring, by ring, by linear_combination -e⟩

theorem Factors.field (h : Factors α a b c d) : field α = fun z => (a * z + b) * (c * z + d) := by
  ext z; unfold Lamination.field num denom; linear_combination z ^ 2 * h.two + z * h.one - h.zero

theorem Factors.symm (h : Factors α a b c d) : Factors α c d a b := ⟨h.two.trans (by ring), h.one.trans (by ring), h.zero.trans (by ring)⟩

theorem Factors.ne_zero (h : Factors α a b c d) (n : rat α ≠ 1) : a ≠ 0 ∨ b ≠ 0 := by
  contrapose! n
  apply rat_eq_one_of <;> apply Rat.cast_injective (α := ℂ_[ℓ]) <;> simp [h.two, h.one, h.zero, n]

theorem Factors.fixed (h : Factors α a b c d) (n : rat α ≠ 1) (m : x ∈ 𝔥 ℓ) : α • x = x ↔ x = -b / a ∨ x = -d / c := by
  have z : x ≠ 0 := norm_pos_iff.1 (m.trans_le (im_le_norm x))
  have k {a b : ℂ_[ℓ]} (h : a ≠ 0 ∨ b ≠ 0) : a * x + b = 0 ↔ x = -b / a := by grind
  rw [← field_eq_zero_iff m, h.field, mul_eq_zero, k (h.ne_zero n), k (h.symm.ne_zero n)]

theorem ratio_conj (α γ : RationalGLUnitDet ℓ) : ratio (γ⁻¹ * α * γ) = ratio α :=
  congrArg₂ (· ^ 2 / ·) (Matrix.trace_units_conj' γ.1 α.1.1) (Matrix.det_units_conj' γ.1 α.1.1)

theorem ratio_sub_four (α : RationalGLUnitDet ℓ) : ratio α - 4 = (α.1.1.trace ^ 2 - 4 * α.1.1.det) / α.1.1.det := by
  rw [ratio, sub_div, mul_div_cancel_right₀ _ α.1.det_ne_zero]

end Tree

theorem rat_eq_one_of_isSquare (h : x ∈ 𝔥 ℓ) (e : α • x = x) (s : IsSquare (α.1.1.trace ^ 2 - 4 * α.1.1.det)) : rat α = 1 := by
  rw [← field_eq_zero_iff h, field, num, denom] at e
  obtain ⟨t, s⟩ := s
  replace s := congrArg (Rat.cast (K := ℂ_[ℓ])) s
  push_cast [Matrix.trace_fin_two, Matrix.det_fin_two] at s
  have : ((2 * α.1 1 0 : ℚ) * x + (α.1 1 1 - α.1 0 0 + t : ℚ)) * ((2 * α.1 1 0 : ℚ) * x + (α.1 1 1 - α.1 0 0 - t : ℚ)) = 0 := by
    push_cast; linear_combination s + 4 * (α.1 1 0 : ℚ) * e
  have c : α.1 1 0 = 0 := by obtain k | k := mul_eq_zero.1 this <;> simpa using (linear_eq_zero h k).1
  have := linear_eq_zero (a := α.1 1 1 - α.1 0 0) (b := -α.1 0 1) h (by push_cast [c] at e ⊢; linear_combination e)
  exact rat_eq_one_of c this.1 this.2

theorem rat_eq_one_of_ratio (h : x ∈ 𝔥 ℓ) (e : α • x = x) (r : ratio α = 4) : rat α = 1 :=
  rat_eq_one_of_isSquare h e ⟨0, by simpa [r, α.1.det_ne_zero] using (ratio_sub_four α).symm⟩

theorem finite_fixed (n : rat α ≠ 1) : {x ∈ 𝔥 ℓ | α • x = x}.Finite :=
  let ⟨a, b, c, d, h⟩ := exists_factors α
  (toFinite {-b / a, -d / c}).subset fun _ m => (h.fixed n m.1).1 m.2

theorem norm_ratio_le (h : γ⁻¹ * α * γ ∈ K ℓ p) : ‖(ratio α : ℚ_[ℓ])‖ ≤ 1 := by
  rw [← Tree.ratio_conj α γ, ratio, Rat.cast_div, norm_div, mem_rationalGLUnitDet.1 (γ⁻¹ * α * γ).2, div_one, ← norm_ratCast, Matrix.trace_fin_two, Rat.cast_pow, Rat.cast_add, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (add_le (mem_K.1 h).1 (mem_K.1 h).2.2.2)

end Maass.Lamination
