import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.FiniteTestFunction

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  {φ φ' f : G k n → ℂ} {a : G k n}

def eqv (ψ : AddChar (Adele k) Circle) (p₀ q : ℕ) (S : Set (Option (Place k))) : Submodule ℂ (G k n → ℂ) where
  carrier := {φ | ∀ a ∈ iwahori k n p₀ q, a ∈ SubgroupAtPlaces k n S → ∀ g, φ (g * a) = affine ψ p₀ a * φ g}
  zero_mem' := by simp
  add_mem' h h' a ha hS g := by simp [h a ha hS, h' a ha hS, mul_add]
  smul_mem' c _ h a ha hS g := by simp [h a ha hS, mul_left_comm]

theorem whittaker_smul (c : ℂ) : whittaker ψ (c • φ) = c • whittaker ψ φ := by
  ext g
  simp [whittaker, mul_assoc, integral_const_mul]

@[simp] theorem whittaker_zero : whittaker ψ (0 : G k n → ℂ) = 0 := by simpa using whittaker_smul (ψ := ψ) (φ := (0 : G k n → ℂ)) 0

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family.Spectral.Phase
