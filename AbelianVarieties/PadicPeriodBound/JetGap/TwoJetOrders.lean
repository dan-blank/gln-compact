import AbelianVarieties.PadicPeriodBound.JetGap.Ground
import AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.LimitCalculus
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Operators
import Mathlib.LinearAlgebra.Lagrange
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open MumfordTateTateForms MumfordTateTateForms.Q MumfordTateTateForms.T Setup PeriodBoundGradedLattices.Arena

variable {K : IntermediateField ℚ ℂ} {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
section
variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] {C' : Type} [Fintype C'] {N T : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ]
variable (C' T μ) in
def mo {S : Type} [CommRing S] (k : (Aff R C (ZMod N))ˣ) (h : Aff R C S) : Matrix (Amb R C C' N T μ) (Amb R C C' N T μ) S :=
  kr S k (h.tau C' T ⊗ₖ (1 : Matrix μ μ S))
end

end PeriodBoundJetGap
