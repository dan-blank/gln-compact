import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Independence
import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Defs
import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.LargePrimePowers
import GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Coefficients

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset MeasureTheory Filter Topology
open Automorphic (pnorm_pos)
open scoped Real

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {B : ℝ} {c : Place F → ℕ → ℂ} {f g : ℝ → Hecke F → ℝ → Circle}

def turn (t : ℝ) (v : Place F) : Circle := Circle.exp (t * -Real.log (pnorm v))

def product (c : Place F → ℕ → ℂ) (Q : ℝ) (ψ : Hecke F) (t : ℝ) : Circle := Circle.exp (full (twist c (turn t)) (Q ^ 2) ψ).im

end SteinbergRankThree.Analysis.Phase
