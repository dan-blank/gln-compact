import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Sequences
import GaussianModel.Foundations.Zeros.EulerProduct.FactorLogarithms
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places

noncomputable section
namespace AutomorphicGLn.Input
open Complex ComplexConjugate NumberField Statement Finset
open GaussianFoundations.Zeros.LFun (loc)
open Weights.Field (resDegree resDegree_pos)

variable {k : Type} [Field k] [NumberField k] {M M' : Power k → ℂ} {p : ℕ} {d : ℝ}

variable (k) in
def placesOver (p : ℕ) : Finset (Place k) := (Weights.Field.finite_below k p).toFinset

@[simp] theorem mem_placesOver {v : Place k} : v ∈ placesOver k p ↔ below v = p := Set.Finite.mem_toFinset _

omit [NumberField k]
variable {α β : Place k → Multiset ℂ}

end AutomorphicGLn.Input
