import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.TateAlgebraModules.RescaleRadius

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]

instance isDomain_mvPowerSeries_fin_one : IsDomain (MvPowerSeries (Fin 1) F) := NoZeroDivisors.to_isDomain _

theorem isPrincipalIdealRing_tateAlgebra_of_norm_eq (c : F) {ρ : ℝ} (hc : ‖c‖ = ρ) (hρ : 0 < ρ) :
    IsPrincipalIdealRing (polyradiusTateAlgebra F 1 (fun _ => ρ)) := by
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.R1_pid F
  exact IsPrincipalIdealRing.of_surjective (tateRescaleEquiv c hc hρ).symm.toRingHom
    (tateRescaleEquiv c hc hρ).symm.surjective

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules
