import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.IwasawaCoordinates

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

variable [IsImaginaryQuadratic k]

variable (k r m) in
def good (Y : ℝ) : Set (G k r × RealAdelicMatrix k (m + 1) r) :=
  {p | (absDet p.1 ≤ Y ∧ (absDet p.1)⁻¹ ≤ Y) ∧ ∀ j, Small Y ((toMat p.2 * p.1.1) (Fin.last m) j)}

variable (e : r + (m + 1) = n)

end AutomorphicGLn.Family.GeometricSide₂.Cut
