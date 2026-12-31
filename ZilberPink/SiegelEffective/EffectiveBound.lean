import ZilberPink.SiegelEffective.Assembly.ConditionalBound
import ZilberPink.SiegelEffective.Monotonicity
import ZilberPink.SiegelEffective.GoodLevels.LevelMultiples
import ZilberPink.SiegelEffective.TraceDivisibility.Conclusion
import ZilberPink.SiegelEffective.ThetaDerivatives.Connection
import ZilberPink.SiegelEffective.ThetaDerivatives.Main
import ZilberPink.SiegelEffective.ThetaAsymptotics.PointwiseCalculus
import ZilberPink.SiegelEffective.ThetaAsymptotics.LeadingTerm
import ZilberPink.SiegelEffective.PeriodMatrixEstimates.Main
import ZilberPink.SiegelEffective.ThetaEquations.BoundedDegree
import ZilberPink.SiegelEffective.ThetaEquations.CuttingOutMain
import ZilberPink.SiegelEffective.ThetaEquations.Equations
import ZilberPink.SiegelEffective.PointCount.Main

set_option autoImplicit false
namespace SiegelEffective
open SiegelZilberPink SiegelZilberPinkAssembly

theorem good_holds : EffectiveGoodLevel :=
  G.good_of (complex_structure_properties_of_open ⟨⟩) (rational_symplectic_action_properties_of_open ⟨⟩) (axSchanuel_lemma_2 ⟨⟩) (axSchanuel_lemma_7 ⟨⟩) (axSchanuel_lemma_60 ⟨⟩) (conn_of_open ⟨⟩) (axSchanuelUniformisation_of_open ⟨⟩)
    (auxiliaryFunction_lemma_3 ⟨⟩)

theorem rest : J.Rest :=
  ⟨top J.mem_iff_quarterCondition, good_holds, P.thetaQuotientEstimateOfInputs_holds J.gaussianMomentCalculus_holds (E.tm_of_gaussianMomentCalculus J.gaussianMomentCalculus_holds) E.theta_leading_term_dominates, P.der_of, QuotientDegreeBound.thetaQuotientAlgebraicityOfInputs₂_of, P.pkg_of, C.cnt_holds, lemNn,
    Q.cut_closed, Q.eqn_of (specialDomainsAdmissible_of_open ⟨⟩) (theta_properties_at_good_level ⟨⟩) (abstractSpace_lemma_2 ⟨⟩) (mod_of_open ⟨⟩) (weaklySpecialAlgebraicity_of_open ⟨⟩) (cmPointsDenseAlgebraic_holds ⟨⟩)
      (auxiliaryFunction_lemma_3 ⟨⟩)⟩

end SiegelEffective
