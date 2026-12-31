import ForMathlib.Derivation.Basic
import ForMathlib.WittJet.Teichmuller
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset MvPolynomial

noncomputable section

namespace WittVector

variable (p : ℕ) {R : Type*} [CommRing R]

variable {p} [Fact p.Prime]

theorem mul_coeff_one [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  obtain ⟨f, formula⟩ := nth_mul_coeff p R 0
  have first (x : WittVector p R) : truncateFun 1 (teichmuller p (x.coeff 0)) = truncateFun 1 x := by
    ext i
    simp
  have zero : f (truncateFun 1 x) (truncateFun 1 y) = 0 := by
    simpa [← map_mul, first] using
      (formula (teichmuller p (x.coeff 0)) (teichmuller p (y.coeff 0))).symm
  simp [formula, zero, mul_comm, add_comm]

variable {K S σ : Type*} [CommRing K] [CommRing S] (f g : MvPolynomial σ (WittVector p K))

variable [Fintype σ] [Algebra K S] [CharP S p]

variable [CharP K p]

end WittVector
