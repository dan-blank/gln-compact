import AbelianVarieties.PadicPeriodBound.JetGap.Ground

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
namespace Gq
variable {ι : Type}
def pz (E : ι → Prop) : Matrix ι ι ℤ := .of fun a b => if a = b ∧ E a then (1 : ℤ) else 0
variable [Fintype ι]
variable {A : Arith} {q : Nat.Primes} {d : ℕ} [DecidableEq ι] [Nonempty ι] (w : Wn A q d ι)
variable {w}
variable (w)
variable {w} {g : ι → ℕ}
def tc (q : Nat.Primes) (E : ℕ → ι → Prop) : ℕ → A.M.Sub ι → ℝ
  | 0, _ => 0
  | k + 1, S => A.tauAt q (pz (E k)) S + tc q E k (cut (E k) S)
end Gq
end PeriodBoundJetGap
