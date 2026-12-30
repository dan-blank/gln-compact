import AbcConjecture.NumberFields.AuxiliaryPolynomial.Count
import AbcConjecture.NumberFields.Elimination.Bounds
import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints
import AbcConjecture.Preliminaries.WittJets.SiegelLemma
import AbcConjecture.Preliminaries.WittJets.LowerTail
import AbcConjecture.Preliminaries.WittJets.Truncation

open MvPolynomial
noncomputable section
namespace AbcNumberFields.Auxiliary
open AbcFoundations.WittJets.WittPolynomials

def AuxiliaryPolynomial : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → Room 3 m D i N T → ∃ P : O K (constDepth 2 (m + 1)), P ≠ 0 ∧ P ∈ dEq p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ weightedDegreeLE p _ K (towerIndicator {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ valGe p K m v e ((e - 1) * D)

end AbcNumberFields.Auxiliary
