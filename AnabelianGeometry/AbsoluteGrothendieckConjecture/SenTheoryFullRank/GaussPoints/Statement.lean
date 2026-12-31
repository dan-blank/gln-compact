import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.BaseField

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

section Over

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure liesOverOpenImage (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (S : W4Base p Cp G) where
  io : ℂ_[p] →+* Cp
  io_norm : ∀ x, ‖io x‖ = ‖x‖
  memIffMemRangeEmbedding : ∀ y : Cp, y ∈ S.C ↔ ∃ x, io x = y
  res : G →* padicInertiaSubgroup p
  res_cont : Continuous res
  res_open : IsOpen ((res.range : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p))
  io_equiv : ∀ (σ : G) (x : ℂ_[p]), σ • io x = io (res σ • x)
  chi_eq : ∀ σ, S.chi σ = inertiaCyclotomicChar p (res σ)
  ι_eq : ∀ a, S.ι a = io ((rankOneBaseCp p).ι a)
  hd : S.d = d
  he : S.e = e
  hh : S.h = d + 1 + e
  act_eq : ∀ σ a, S.act σ (a ∘ Fin.cast hh) = act (res σ) a ∘ Fin.cast hh
  c_eq : ∀ j a, S.c (Fin.cast (congrArg (· + 1) hd).symm j) (a ∘ Fin.cast hh) = io (c j a)
  up_eq : ∀ l a, S.up (Fin.cast he.symm l) (a ∘ Fin.cast hh) = io (up l a)
  smul_parameter_eq : ∀ (σ : G) j, σ • S.ta j = S.ta j
  De_of : ∀ σ : G, (∀ x ∈ S.C, σ • x = x) → σ ∈ S.De

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {S : W4Base p Cp G} {L : LeafData S}

end Over

def smallTranslationPreservesNorm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
      (∀ j, δ j ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) → (∀ l, δ' l ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
      (∀ j, ‖δ j‖ ≤ ρ) → (∀ l, ‖δ' l‖ ≤ ρ) →
      ∀ Y : padicRationalSpace p S.h → Cp, (∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) →
        (∀ t ∈ S.T, Y t = AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.normedFieldExpSeries (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.lieCoordPairing S t δ δ')) →
        ∀ (s : Finset (padicRationalSpace p S.h)) (cf : padicRationalSpace p S.h → Cp), (∀ b ∈ s, b ∈ S.lat n) →
          (∀ b ∈ s, cf b ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
          S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * cf b))) =
            S.snorm (∑ b ∈ s, S.mono b (MvPowerSeries.C (cf b)))

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
