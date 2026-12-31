import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField Complex Filter Polynomial

namespace Forms
variable {k : Type} [Field k] [NumberField k] (F : Forms k)

def twists (N : ℕ) (bad : Finset ℕ) : Set F.Form :=
  {σ | F.IsRegular σ ∧ F.rank σ = N ∧ (Ideal.absNorm (F.cond σ)).primeFactors ⊆ bad}

def HolIn (M : Power k → ℂ) (δ A : ℝ) (N : ℕ) : Prop :=
  ∀ bad, ∃ c, ∀ σ ∈ F.twists N bad, ∃ L, HolomorphicContinuationBound (M * F.seq σ) δ A c (Ideal.absNorm (F.cond σ)) (F.archConductor σ) L

end Forms

abbrev AllForms := ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], Forms k

end AutomorphicGLn.Statement
