import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

open Classical

section Quot

variable (p : ℕ) [Fact p.Prime]

def appendAdditiveForms {V : Type} [AddCommGroup V] {d f : ℕ} (c : Fin (d + 1) → (V →+ ℂ_[p]))
    (nu : Fin f → (V →+ ℂ_[p])) : Fin (d + f + 1) → (V →+ ℂ_[p]) :=
  fun j => Fin.append c nu (Fin.cast (by omega) j)

structure hodgeTateQuotient (d f e e'' : ℕ) where
  actA : padicInertiaSubgroup p →* (padicRationalSpace p (d + f + 1 + (e + e'')) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + f + 1 + (e + e'')))
  c : Fin (d + 1) → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  nu : Fin f → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  upb : Fin e → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  upp : Fin e'' → (padicRationalSpace p (d + f + 1 + (e + e'')) →+ ℂ_[p])
  htA : isHodgeTateDatum p (d + f) (e + e'') actA (appendAdditiveForms p c nu) (Fin.append upb upp)
  actB : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
  cb : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
  upB : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
  htB : isHodgeTateDatum p d e actB cb upB
  q : padicRationalSpace p (d + f + 1 + (e + e'')) →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)
  q_lat : ∀ a : padicRationalSpace p (d + f + 1 + (e + e'')), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1
  q_onto : ∀ b : padicRationalSpace p (d + 1 + e), (∀ i, ‖b i‖ ≤ 1) →
    ∃ a, (∀ i, ‖a i‖ ≤ 1) ∧ q a = b
  q_equiv : ∀ σ a, q (actA σ a) = actB σ (q a)
  c_eq : ∀ j a, c j a = cb j (q a)
  upb_eq_comp : ∀ l a, upb l a = upB l (q a)

end Quot

section Sub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

def taylorSeriesAtPoint (z : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) : padicComplexPowerSeries p h :=
  fun I => AbsoluteGrothendieck.MultivariableSenOperator.J.taylorCoeffAt z f I

end Sub

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
