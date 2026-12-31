import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth.Basic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory ComplexConjugate Topology Filter
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n r d d' : ℕ} {φ φ' : G k n → ℂ} {A A' : ℝ} {ι : Type*}

open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace Calculus

open Classical in
def near (φ : G k n → ℂ) (g : G k n) (a : Lie n) : ℂ := if h : IsUnit a then φ (g * atInfinity h.unit) else 0

@[simp] theorem near_val (g : G k n) (a : GL (Fin n) ℂ) : near φ g a.1 = φ (g * atInfinity a) := by simp [near]

end Calculus
open Calculus

end AutomorphicGLn.Family
