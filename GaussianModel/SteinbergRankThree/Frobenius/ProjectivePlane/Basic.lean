import GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

namespace SteinbergRankThree.Frobenius.Unif
open Finset Matrix IsUltrametricDist
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {A : Type*} [AddCommMonoid A] {g : ϖ.group} {x y : ℚ_[p]}

theorem one_lt_prime : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
theorem prime_pos : (0 : ℝ) < p := one_pos.trans one_lt_prime

variable (ϖ) in
def special (M : Matrix (Fin 3) (Fin 3) ℚ_[p]) (h : M.det = 1 := by simp [Matrix.det_fin_three]) : ϖ.group :=
  ⟨SpecialLinearGroup.toGL ⟨M, h⟩, 0, Units.ext (by simpa [SpecialLinearGroup.toGL] using h.symm)⟩

@[simp] theorem val_special (M h) : (ϖ.special M h).1.1 = M := rfl
theorem val_S : ϖ.S.1.1 = diagonal ![ϖ.val.1⁻¹, 1, 1] := by
  refine congrArg diagonal (funext fun i => ?_)
  fin_cases i <;> simp

theorem scale_apply (g) : ϖ.scale g = ‖g.1.1.det‖ := rfl

theorem mem_K : g ∈ ϖ.K ↔ (∀ i j, ‖g.1.1 i j‖ ≤ 1) ∧ ‖g.1.1.det‖ = 1 := mem_maximalAt

theorem scale_of_mem (h : g ∈ ϖ.K) : ϖ.scale g = 1 := (mem_K.1 h).2

@[simp] theorem scale_S : ϖ.scale ϖ.S = p := by simp [scale_apply, val_S, Fin.prod_univ_three, ϖ.norm_val]

@[simp] theorem scale_special (M h) : ϖ.scale (ϖ.special M h) = 1 := by simp [scale_apply, h]

theorem special_mem {M h} : ϖ.special M h ∈ ϖ.K ↔ ∀ i j, ‖M i j‖ ≤ 1 := by simp [mem_K, h]

theorem det_of_mem (h : g ∈ ϖ.K) : g.1.det = 1 := by
  obtain ⟨j, e⟩ := g.2
  have s : ‖g.1.det.1‖ = 1 := scale_of_mem h
  rw [← e, Units.val_zpow_eq_zpow_val, norm_zpow, ϖ.norm_val, _root_.inv_zpow, inv_eq_one, zpow_eq_one_iff_right₀ prime_pos.le one_lt_prime.ne'] at s
  simp [← e, s]

theorem isCompact_K : IsCompact (ϖ.K : Set ϖ.group) := by
  rw [Subtype.isCompact_iff]
  convert (isCompact_maximalAt (p := p)).inter_right (isClosed_eq Units.continuous_val.matrix_det (continuous_const (y := 1)))
  ext k
  exact ⟨fun ⟨g, h, e⟩ => e ▸ ⟨h, congrArg Units.val (det_of_mem h)⟩, fun ⟨h, d⟩ => ⟨⟨k, 0, Units.ext (by simpa using d.symm)⟩, h, rfl⟩⟩

end
end SteinbergRankThree.Frobenius.Unif
