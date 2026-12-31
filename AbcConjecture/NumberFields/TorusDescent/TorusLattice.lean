module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.TorusTowers
open MvPolynomial NumberField AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def InLattice {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def LatticeGain {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ) (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, InLattice q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def HasArcs {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ) (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def symbolSize (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def Symbols : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ symbolSize d ∧
  (∀ i, Small 2 (symbolSize d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
    HasArcs ξ (charCoeff d x₀) v →
    LatticeGain (fun i : {i // aeval (charCoeff d x₀) (ξ i) ≠ 0} => aeval (charCoeff d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (charCoeff d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcVojtaHyperbolicity.ht x₀ - AbcVojtaHyperbolicity.normalizedLogRadical x₀ - Real.log |(discr F : ℝ)| / d) - symbolSize d)

end AbcNumberFields.TorusTowers
