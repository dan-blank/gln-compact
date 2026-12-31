import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}


section Act

variable (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L)

theorem act_coeffs (σ : G) (F : S.PS) :
    (fun I => σ • coeff I F : S.PS) = MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_map]
  rfl

theorem act_X_int (i : Fin S.g) : (X i : S.PS) ∈ S.integralPowerSeries := by
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem act_hsX (σ : G) : HasSubst (fun i : Fin S.g => Y.act σ (X i)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    show constantCoeff (Y.act σ ((⟨X i, act_X_int i⟩ : S.integralPowerSeries) : S.PS)) = 0
    rw [Y.act_int]
    exact L.actR_X σ _ (constantCoeff_X i)

theorem act_eq_subst (σ : G) (F : S.PS) :
    Y.act σ F = subst (fun i => Y.act σ (X i))
      (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F) := by
  rw [Y.act_subst, act_coeffs]

theorem leafFunctionData_act_one (σ : G) : Y.act σ 1 = 1 := by
  rw [act_eq_subst Y σ 1, map_one, ← coe_substAlgHom (act_hsX Y σ), map_one]

theorem leafFunctionData_act_sub (σ : G) (F F' : S.PS) : Y.act σ (F - F') = Y.act σ F - Y.act σ F' := by
  rw [act_eq_subst Y σ (F - F'), act_eq_subst Y σ F, act_eq_subst Y σ F', map_sub,
    subst_sub (act_hsX Y σ)]

end Act

end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
