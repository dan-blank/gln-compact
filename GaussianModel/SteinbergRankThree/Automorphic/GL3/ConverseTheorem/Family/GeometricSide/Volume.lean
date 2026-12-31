import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.LatticeShortVectors
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  [IsImaginaryQuadratic k]

theorem SupportVolume.isQuot_mirabolicQuotMeasure : IsQuot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n) (mirabolicQuotMeasure k n) :=
  (unimodular_of_le_global (inf_le_left.trans inf_le_left)).isQuot (unimodular_real k n).toIsClosedSub fun _ h => h.1.2

instance : SFinite (mirabolicQuotMeasure k n) := SupportVolume.isQuot_mirabolicQuotMeasure.sfinite

end AutomorphicGLn.Family.GeometricSide₂
