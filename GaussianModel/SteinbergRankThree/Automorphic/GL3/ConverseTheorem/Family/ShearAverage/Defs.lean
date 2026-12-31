import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix

variable {k : Type} [Field k] [NumberField k] {n r m : ℕ}

variable (k) in
def adeleCell : Set (Adele k) := Classical.epsilon fun s =>
  MeasurableSet s ∧ IsCompact (closure s) ∧ ∀ x, ∃! a : k, principal k a + x ∈ s

variable (k) in
def cellMeasure (m r : ℕ) : Measure (Fin m → Fin r → Adele k) :=
  ProbabilityTheory.cond volume {y | ∀ i j, y i j ∈ adeleCell k}

end AutomorphicGLn.Family
