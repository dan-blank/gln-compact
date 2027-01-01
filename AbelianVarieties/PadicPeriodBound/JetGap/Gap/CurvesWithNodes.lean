import AbelianVarieties.PadicPeriodBound.JetGap.Ground
import AbelianVarieties.PadicPeriodBound.JetGap.DeRhamLine
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Operators
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.LimitCalculus
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GaloisAction
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval
import AbelianVarieties.PadicPeriodBound.JetGap.TateLine
import AbelianVarieties.PadicPeriodBound.JetGap.IntegralCoordinates
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

set_option backward.isDefEq.respectTransparency false
open PP HarderNarasimhan HarderNarasimhan.FrobeniusContact Polynomial
def gz (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, v + 1; 0, 1]
section
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}
def dat (hk : ∀ v w : Fin k, ((v : ℕ) : K) = (w : ℕ) → v = w) (z : Fin k → M.F) (R : ℕ) : Data M k where
  g v := intCastMatrix₂ K (gz v)
  det v := by simp [intCastMatrix₂, gz, det_fin_two]
  apart v w n e := n (hk _ _ (by simpa [intCastMatrix₂, gz] using e.symm))
  z v := intPart R (z v)
  R _ := R
  int _ := intLab_intPart _ _
theorem lin_eq {D : Data M k} (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (v) (s : K) : D.lin v (s, 1) = s + (v + 1) := by
  simp [Data.lin, hg, intCastMatrix₂, gz]
theorem pid {x y z : K[X]} (h : x * y = z) (i j : ℕ) : z ^ j * (i.descFactorial j • x ^ (i - j)) = x ^ i * (i.descFactorial j • y ^ j) := by
  rcases lt_or_ge i j with g | g
  · simp [Nat.descFactorial_of_lt g]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le g
  rw [← h, Nat.add_sub_cancel_left, nsmul_eq_mul, nsmul_eq_mul]
  ring
end
variable {A : Arith} {k : ℕ} {D : Data A.M k} (hg : ∀ v, D.g v = intCastMatrix₂ ℚ (gz v))
include hg
end PeriodBoundJetGap.Gap.Crv
