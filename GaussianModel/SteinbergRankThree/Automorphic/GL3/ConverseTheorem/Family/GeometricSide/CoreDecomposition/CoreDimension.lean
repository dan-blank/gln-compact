import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.ShortDirectionsVolume
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LongQuotient

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k] {ℓ : ℕ → ℝ}

instance instCountableSubmoduleRatForallFin : Countable (Submodule ℚ (Fin n → ℚ)) :=
  Function.Surjective.countable (f := fun s : Finset (Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n → ℚ))) IsNoetherian.noetherian

end AutomorphicGLn.Family.GeometricSide₂.Cut
