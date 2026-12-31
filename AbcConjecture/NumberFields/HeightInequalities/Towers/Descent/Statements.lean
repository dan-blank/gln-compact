module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Descent

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Descent
open MvPolynomial AbcVojtaHyperbolicity Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers
open Fintype (card)

def TangentQuotients : Prop := Leaf TangentQuot

def DescentRatios : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

end AbcNumberFields.Extra.Towers.Descent
