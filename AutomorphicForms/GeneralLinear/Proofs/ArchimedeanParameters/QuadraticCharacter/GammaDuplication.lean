import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient
import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open Filter Complex Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.ParameterGodementJacquet

theorem cancel {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h0 : ∃ s, f s ≠ 0) (h : ∀ s, f s * g s = 0) : ∀ s, g s = 0 := by
  obtain ⟨s₀, hs₀⟩ := h0
  have hU : IsOpen {s | f s ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
  have := identity_theorem_of_eqOn_open hg (differentiable_const (0 : ℂ)) hU (z₀ := s₀) hs₀ (fun s hs => (mul_eq_zero.1 (h s)).resolve_left hs)
  intro s; rw [this]

section
variable (𝕜 : Type) [RCLike 𝕜]
theorem EL_multiset_add (L L' : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 (L + L') s = GaussianGammaProductLeft 𝕜 L s * GaussianGammaProductLeft 𝕜 L' s := by simp [GaussianGammaProductLeft]
theorem ER_multiset_add (L L' : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 (L + L') s = GaussianGammaProductRight 𝕜 L s * GaussianGammaProductRight 𝕜 L' s := by simp [GaussianGammaProductRight]
theorem EL_nsmul_eq_pow (d : ℕ) (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 (d • L) s = GaussianGammaProductLeft 𝕜 L s ^ d := by
  induction d with
  | zero => simp [GaussianGammaProductLeft]
  | succ d ih => rw [succ_nsmul, EL_multiset_add, ih, pow_succ]
theorem ER_nsmul_eq_pow (d : ℕ) (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 (d • L) s = GaussianGammaProductRight 𝕜 L s ^ d := by
  induction d with
  | zero => simp [GaussianGammaProductRight]
  | succ d ih => rw [succ_nsmul, ER_multiset_add, ih, pow_succ]
theorem EL_sum_eq_prod₂ {ι : Type} (t : Finset ι) (L : ι → Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 (∑ i ∈ t, L i) s = ∏ i ∈ t, GaussianGammaProductLeft 𝕜 (L i) s := by
  induction t using Finset.induction_on with
  | empty => simp [GaussianGammaProductLeft]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, EL_multiset_add, ih]
theorem ER_sum_eq_prod₃ {ι : Type} (t : Finset ι) (L : ι → Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 (∑ i ∈ t, L i) s = ∏ i ∈ t, GaussianGammaProductRight 𝕜 (L i) s := by
  induction t using Finset.induction_on with
  | empty => simp [GaussianGammaProductRight]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ER_multiset_add, ih]
end

end GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
