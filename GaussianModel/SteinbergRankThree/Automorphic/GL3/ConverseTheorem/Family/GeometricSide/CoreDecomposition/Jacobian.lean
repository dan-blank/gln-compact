import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

variable (k) in
abbrev RealAdelicMatrix (s r : ℕ) := Fin s → Fin r → realAdeles k

def toMat (x : RealAdelicMatrix k s r) : Matrix (Fin s) (Fin r) (Adele k) := .of fun i j => (x i j).1

@[fun_prop] theorem continuous_toMat : Continuous (toMat : RealAdelicMatrix k s r → _) :=
  continuous_matrix fun i j => by simp only [toMat, of_apply]; fun_prop

instance : (volume : Measure (Fin r → realAdeles k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

instance : (volume : Measure (RealAdelicMatrix k s r)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

variable (k) in
def cell : Set (realAdeles k) := {x | IsInt x.1 ∧ x.1.1.re ∈ Set.Ico (0 : ℝ) 1}

variable (k m r) in
def strip : Set (RealAdelicMatrix k (m + 1) r) := {x | ∀ (i : Fin m) j, x i.castSucc j ∈ cell k}

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family.GeometricSide₂.Cut
