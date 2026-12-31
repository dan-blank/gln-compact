import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.QuadraticInduction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.RankinSelbergPoles
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open AutomorphicGLn.Statement AutomorphicGLn.Input Polynomial Filter
open Weights.Field (resDegree)
open scoped Classical

def eulerPoly (t : Multiset ℂ) (x : ℂ) : ℂ := (t.map fun z => 1 - z * x).prod

variable {t u : Multiset ℂ}

theorem eulerPoly_add (x : ℂ) : eulerPoly (t + u) x = eulerPoly t x * eulerPoly u x := by simp [eulerPoly]

variable {Q : RationalCuspForms} {k : Type} [Field k] [NumberField k] {F : Forms k}

theorem exists_induced (B : Q.BaseChange F) (l : Multiset F.Form) :
    ∃ (Θ : Multiset Q.Form) (S : Finset ℕ), ∀ p : ℕ, p.Prime → quadChar k p = 1 ∨ p ∉ S → ∀ s : ℂ,
      eulerPoly (Q.params Θ p) (p ^ (-s)) = ∏ v ∈ placesOver k p, eulerPoly (l.bind (F.α · v)) (ResidueFieldSize v ^ (-s)) := by
  induction l using Multiset.induction with
  | empty => exact ⟨0, ∅, by simp [eulerPoly]⟩
  | cons σ l h =>
    obtain ⟨Θ, S, h⟩ := h
    obtain ⟨Θ', S', h'⟩ := B.induction σ
    refine ⟨Θ' + Θ, S' ∪ S, fun p hp o s => ?_⟩
    simp only [params_add, Multiset.cons_bind, eulerPoly_add, Finset.prod_mul_distrib, h p hp (by grind)]
    exact congrArg (· * _) ((h' p hp (by grind) s).trans (finprod_cond_eq_prod_of_cond_iff _ fun _ => mem_placesOver.symm))

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Converse.Rational
