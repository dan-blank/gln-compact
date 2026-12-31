import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.TestFunction.Iwahori
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q : ℕ} {f : G k n → ℂ} {a b : G k n}

omit [IsImaginaryQuadratic k]

theorem mem_iwahori_of_mem_principalCongruenceAdelic (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ PrincipalCongruenceAdelic k n (p₀ ^ 2 * q)) :
    a ∈ iwahori k n p₀ q ∧ affine ψ p₀ a = 1 :=
  ⟨principalCongruenceAdelic_le_Iwahori ((dvd_pow_self p₀ two_ne_zero).mul_right q) (dvd_mul_left _ _) ha,
    affine_of_mem_principalCongruenceAdelic hψ hn (principalCongruenceAdelic_mono (dvd_mul_right _ _) ha)⟩

end AutomorphicGLn.Family.Spectral
