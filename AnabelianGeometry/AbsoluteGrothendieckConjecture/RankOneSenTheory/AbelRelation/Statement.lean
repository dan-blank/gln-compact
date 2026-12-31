import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def evalCpSeries {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : ℂ_[p] :=
  ∑' J : Fin h →₀ ℕ, coeff J f * ∏ i, z i ^ (J i)

def isTorsionPointOfLevel {h : ℕ} (n : ℕ) (z : Fin h → ℂ_[p]) : Prop := ∀ i, (1 + z i) ^ (p ^ n) = 1

def seriesFrobenius {h : ℕ} (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin h => onePlusXPadicPow p i (p : ℤ_[p]) - 1) f

def isFrobeniusLog {h : ℕ} (c ν : padicIntMvPowerSeries p h) : Prop :=
  ∃ y : padicIntMvPowerSeries p h, c ^ p = seriesFrobenius p c * (1 + C (p : ℤ_[p]) * y) ∧
    ∀ I, ((coeff I ν : ℤ_[p]) : ℚ_[p]) =
      ∑' k : ℕ, ((-1 : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k / ((k : ℚ_[p]) + 1)) *
        ((coeff I (y ^ (k + 1)) : ℤ_[p]) : ℚ_[p])

def homEqZeroOfCoboundary : Prop :=
  ∀ (H : Subgroup (padicInertiaSubgroup p)) (g : padicInertiaSubgroup p → ℤ_[p]) (v : ℂ_[p]),
    IsOpen (H : Set (padicInertiaSubgroup p)) → ContinuousOn g H →
    (∀ σ ∈ H, ∀ τ ∈ H, g (σ * τ) = g σ + g τ) →
    (∀ τ ∈ H, τ • v - v = (rankOneBaseCp p).ι (g τ)) → ∀ τ ∈ H, g τ = 0

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
