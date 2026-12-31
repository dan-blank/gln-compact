import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar

noncomputable section
namespace AutomorphicGLn.Family.FlickerUnfolding
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {Γ H : Subgroup (G k n)}

instance : SMul ↥(global k n ⊓ real k n ⊓ H) (Cosets H) := ⟨fun γ c => ⟦c.out * (⟨γ, γ.2.1.1, γ.2.2⟩ : ↥(global k n ⊓ H))⁻¹⟧⟩

theorem smul_eq_iff {γ : ↥(global k n ⊓ real k n ⊓ H)} {c c' : Cosets H} :
    γ • c = c' ↔ c'.out.1 * γ * c.out.1⁻¹ ∈ Uni k n := by
  conv_lhs => rw [← c'.out_eq]
  exact cosets_eq.trans (by simp [mul_assoc])

instance : MulAction ↥(global k n ⊓ real k n ⊓ H) (Cosets H) where
  one_smul c := smul_eq_iff.2 (by simp)
  mul_smul a b c := smul_eq_iff.2 (by
    simpa [mul_assoc] using mul_mem (smul_eq_iff.1 (rfl : a • b • c = _)) (smul_eq_iff.1 (rfl : b • c = _)))

variable [IsImaginaryQuadratic k]

variable {X : Type*} [Countable X] [MulAction Γ X] {f : X → G k n → ℂ}

end AutomorphicGLn.Family.FlickerUnfolding
