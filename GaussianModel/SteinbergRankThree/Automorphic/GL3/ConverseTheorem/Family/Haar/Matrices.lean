import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Haar
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Matrix

variable {k : Type} [Field k] [NumberField k] {r s : ℕ}

instance : SecondCountableTopology (realAdeles k) := inferInstanceAs (SecondCountableTopology (realAdeles k : Set (Adele k)))

instance : SigmaFinite (volume : Measure (Fin s → Fin r → realAdeles k)) :=
  have : SigmaFinite (volume : Measure (Fin r → realAdeles k)) := Measure.pi.sigmaFinite _
  Measure.pi.sigmaFinite _

instance : (volume : Measure (Fin s → Fin r → realAdeles k)).IsAddHaarMeasure :=
  have : (volume : Measure (Fin r → realAdeles k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.pi.isAddHaarMeasure _

def blockWeight (r : ℕ) (g : G k s) : ℝ≥0∞ := .ofReal (absDet g ^ (-(r / 2) : ℝ))

variable (Φ : Matrix (Fin s) (Fin r) (Adele k) → ℝ≥0∞)

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family.Haar
