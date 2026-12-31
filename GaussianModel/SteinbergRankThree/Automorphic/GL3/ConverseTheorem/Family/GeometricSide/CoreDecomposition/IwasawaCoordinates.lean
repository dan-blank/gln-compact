import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Volume
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.Jacobian
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.Stabiliser

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

instance (Γ : Subgroup (G k n)) (H) : SFinite (dquot Γ H) := by unfold dquot; infer_instance

instance : SFinite (volume : Measure (RealAdelicMatrix k s r)) := inferInstance

variable (k r m) in
def outer : Measure (G k r × RealAdelicMatrix k (m + 1) r) :=
  (dquot (global k r ⊓ real k r) (real k r)).prod (volume.restrict (strip k r m))

instance : SFinite (outer k r m) := by unfold outer; infer_instance

def point (e : r + s = n) (p : (G k r × RealAdelicMatrix k s r) × G k s) : G k n := block e p.1.1 (toMat p.1.2 * p.1.1.1) p.2

@[fun_prop] theorem continuous_point (e : r + s = n) : Continuous (point e : _ → G k n) :=
  continuous_block e (by fun_prop) (.matrix_mul (by fun_prop) (by fun_prop)) (by fun_prop)

variable [IsImaginaryQuadratic k]

variable (e : r + (m + 1) = n)

end AutomorphicGLn.Family.GeometricSide₂.Cut
