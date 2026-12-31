import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open Filter Topology ComplexConjugate AutomorphicGLn.Statement

def powerSum (t : Multiset ℂ) (j : ℕ) : ℂ := (t.map (· ^ j)).sum

@[simp] theorem powerSum_zero (j : ℕ) : powerSum 0 j = 0 := rfl

@[simp] theorem powerSum_add (t u : Multiset ℂ) (j : ℕ) : powerSum (t + u) j = powerSum t j + powerSum u j := by
  simp [powerSum]

@[simp] theorem powerSum_cons (z : ℂ) (t : Multiset ℂ) (j : ℕ) : powerSum (z ::ₘ t) j = z ^ j + powerSum t j := by
  simp [powerSum]

def pairing (α β : ℕ → Multiset ℂ) (p j : ℕ) : ℝ := (powerSum (α p) j * conj (powerSum (β p) j)).re

variable {Q : RationalCuspForms}

@[simp] theorem params_zero (p : ℕ) : Q.params 0 p = 0 := rfl

@[simp] theorem params_cons (π l) (p : ℕ) : Q.params (π ::ₘ l) p = Q.α π p + Q.params l p := Multiset.cons_bind ..

@[simp] theorem params_add (l l') (p : ℕ) : Q.params (l + l') p = Q.params l p + Q.params l' p := Multiset.add_bind ..

variable (H : Q.RationalCuspFormHypotheses)
include H

end AutomorphicGLn.Converse.Rational
