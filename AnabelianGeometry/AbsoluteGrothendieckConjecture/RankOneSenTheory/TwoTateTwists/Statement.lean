import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Basic

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.PadicGaloisTowers.Top MvPowerSeries Filter Topology

noncomputable section

open Classical

variable (p : ℕ) [Fact p.Prime]

def galoisActionOneVar (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin 1) ℂ_[p]) : MvPowerSeries (Fin 1) ℂ_[p] :=
  MvPowerSeries.subst
    (fun _ : Fin 1 => MvPowerSeries.map (rankOneBaseCp p).ι (onePlusXPadicPow p (0 : Fin 1) (inertiaCyclotomicCharVal p σ) - 1))
    (fun I => σ • coeff I f : MvPowerSeries (Fin 1) ℂ_[p])

structure gaussCompletedField (n : ℕ) where
  F : Type
  instNF : NontriviallyNormedField F
  instUltrametric : IsUltrametricDist F
  instCS : CompleteSpace F
  ι : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n) →+* F
  ι_norm : ∀ f, ‖ι f‖ = polyradiusGaussNorm (fun _ => torsionPointRadius p n) (f : MvPowerSeries (Fin 1) ℂ_[p])
  dense : ∀ (y : F) (ε : ℝ), 0 < ε → ∃ a b : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n),
    ι b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε
  cst : ℂ_[p] →+* F
  cst_eq : ∀ a, cst a = ι (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.tateConst (fun _ => torsionPointRadius p n) a)
  act : padicInertiaSubgroup p → F →+* F
  act_norm : ∀ σ x, ‖act σ x‖ = ‖x‖
  act_mul : ∀ σ τ x, act (σ * τ) x = act σ (act τ x)
  act_ι : ∀ σ (f g : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n)),
    (g : MvPowerSeries (Fin 1) ℂ_[p]) = galoisActionOneVar p σ f → act σ (ι f) = ι g
  δ : F →+ F
  δ_mul : ∀ x y, δ (x * y) = x * δ y + y * δ x
  δ_norm : ∀ x, ‖δ x‖ ≤ (torsionPointRadius p n)⁻¹ * ‖x‖
  δ_ι : ∀ f g : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n),
    (g : MvPowerSeries (Fin 1) ℂ_[p]) = (1 + X 0) * pderiv (R := ℂ_[p]) 0 (f : MvPowerSeries (Fin 1) ℂ_[p]) →
    δ (ι f) = ι g
  s_mem : logOneAddX₂ p (0 : Fin 1) ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n)

attribute [instance] gaussCompletedField.instNF gaussCompletedField.instUltrametric gaussCompletedField.instCS

variable {p}

def gaussCompletedField.s {n : ℕ} (Fd : gaussCompletedField p n) : Fd.F := Fd.ι ⟨logOneAddX₂ p (0 : Fin 1), Fd.s_mem⟩

structure gaussFieldPowMap {m n : ℕ} (Fm : gaussCompletedField p m) (Fn : gaussCompletedField p n) (k : ℕ) where
  π : Fm.F →+* Fn.F
  π_norm : ∀ x, ‖π x‖ = ‖x‖
  π_act : ∀ σ x, π (Fm.act σ x) = Fn.act σ (π x)
  π_ι : ∀ (f : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p m)) (g : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n)),
    (g : MvPowerSeries (Fin 1) ℂ_[p]) = MvPowerSeries.subst
      (fun _ : Fin 1 => ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) ℂ_[p])) (f : MvPowerSeries (Fin 1) ℂ_[p]) →
    π (Fm.ι f) = Fn.ι g

def gaussFieldPowMap.pk {m n k : ℕ} {Fm : gaussCompletedField p m} {Fn : gaussCompletedField p n} (π : gaussFieldPowMap Fm Fn k)
    (f : MvPowerSeries (Fin 1) Fm.F) : MvPowerSeries (Fin 1) Fn.F :=
  MvPowerSeries.subst (fun _ : Fin 1 => ((1 + X 0) ^ (p ^ k) - 1 : MvPowerSeries (Fin 1) Fn.F))
    (MvPowerSeries.map π.π f)

variable (p)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
