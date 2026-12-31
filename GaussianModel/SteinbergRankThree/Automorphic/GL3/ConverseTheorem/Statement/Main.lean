import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

namespace AutomorphicGLn.Statement

def Forms.SatisfiesClassicalTheorems {k : Type} [Field k] [NumberField k] (F : Forms k) : Prop :=
  Nonempty F.ImaginaryQuadraticCuspFormHypotheses ∧ ∃ V, Adelic.AdelicCuspFormHypotheses F V

def AllSatisfyClassicalTheorems (Q : RationalCuspForms) (F : AllForms) : Prop :=
  Q.RationalCuspFormHypotheses ∧ ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], (F k).SatisfiesClassicalTheorems ∧ Q.BaseChange (F k)

end AutomorphicGLn.Statement
