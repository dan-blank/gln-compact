module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.StepDegrees

public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace StepOfLevelZero

section Forms
variable {K : Type} [Field K] {d r : ℕ}

def factor (aPow : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) (i : Fin d) :
    MvPolynomial (Letter r × Fin d) K :=
  if j ≤ (i : ℕ) then firstFactor K d r aPow h i else stepFactor K d r aPow (E ((i : ℕ) + 1)) δ i

end Forms

theorem bar_mem_dLe {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ} (hf : f.totalDegree ≤ n) :
    bar p dep K f ∈ weightedDegreeLE p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_dLe.2 fun b hb => ?_
  rw [mem_dEq.1 (bar_mem_dEq (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end StepOfLevelZero

end AbcNumberFields.BinaryForm.AlgebraAtPrime
