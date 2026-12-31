import AbelianVarieties.PadicPeriodBound.JetGap.Gap.Statement
import Mathlib.Probability.CDF
import AbcConjecture.Foundations.HarderNarasimhan.IntegerSteps.IntegerFiltrations
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength
import Mathlib.Data.Nat.Choose.Vandermonde

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] {T : ℕ}

def der (α : V →₀ ℕ) : Matrix (Mon V T) (Mon V T) ℚ := fun d e => if e.1 = d.1 + α then ∏ v, ((e.1 v).choose (α v) : ℚ) else 0
def Gd (n e : ℕ) (c : Mon V T) : Prop := c.1.degree + n ≤ T ∧ c.1.degree % n + e ≤ n
variable {A : Arith} {ι : Type} [Fintype ι]
end PeriodBoundJetGap.Gap.Crv
