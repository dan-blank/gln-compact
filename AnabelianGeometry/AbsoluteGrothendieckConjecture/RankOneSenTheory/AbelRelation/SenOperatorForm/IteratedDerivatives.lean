import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.Derivations

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}

def iteratedLogCoordDeriv (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (w : List (Fin (d + 1 + e)))
    (f : padicComplexPowerSeries p (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  w.foldr (fun k g => logCoordDeriv p c up k g) f

variable {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

@[simp] theorem iteratedLogCoordDeriv_nil (f : padicComplexPowerSeries p (d + 1 + e)) : iteratedLogCoordDeriv c up [] f = f := rfl

@[simp] theorem iteratedLogCoordDeriv_cons (k : Fin (d + 1 + e)) (w : List (Fin (d + 1 + e)))
    (f : padicComplexPowerSeries p (d + 1 + e)) :
    iteratedLogCoordDeriv c up (k :: w) f = logCoordDeriv p c up k (iteratedLogCoordDeriv c up w f) := rfl

variable {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {uu : Fin e → padicComplexPowerSeries p (d + 1 + e)}

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
