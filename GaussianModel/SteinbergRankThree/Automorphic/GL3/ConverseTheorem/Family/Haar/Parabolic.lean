import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Product
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Matrices

noncomputable section
namespace AutomorphicGLn.Family.Haar
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n n' r s : ℕ} {H H' H'' S : Set (G k n)} {μ μ' ν : Measure (G k n)}
  {E : Type*} [NormedAddCommGroup E] {a : G k n}
  (e : r + s = n)

theorem continuous_absDet_rpow (t : ℝ) : Continuous fun g : G k n => absDet g ^ t :=
  continuous_absDet.rpow_const fun g => .inl (absDet_pos g).ne'

@[fun_prop] theorem measurable_blockWeight : Measurable (blockWeight r : G k s → _) :=
  (continuous_absDet_rpow _).measurable.ennreal_ofReal

variable [IsImaginaryQuadratic k]

variable {a : G k r} {b : G k s} {c : Matrix (Fin s) (Fin r) (Adele k)}

end AutomorphicGLn.Family.Haar
