import ZilberPink.SiegelEffective.Assembly.Preliminaries
import ZilberPink.SiegelEffective.EffectiveHeightBound.Main
import ZilberPink.SiegelEffective.ThetaDerivatives.QuarticRelation
import ZilberPink.SiegelEffective.ThetaDerivatives.SublatticeSums
import ZilberPink.SiegelEffective.ThetaEquations.Statement

set_option autoImplicit false
namespace SiegelEffective.J
open SiegelZilberPink SiegelZilberPinkAssembly

theorem gaussianMomentCalculus_holds : P.GaussianMomentCalculus := P.M.gaussianMomentCalculus_of (axSchanuel_lemma_13 ⟨⟩)
theorem mem_iff_quarterCondition (g M : ℕ) (hM : 0 < M) (T : Finset (LevelCharacteristic g M)) : T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T :=
  mem_quarterTransversals.trans (Bridge.isQT_iff_quarterTransversal hM T)
theorem htn : HTn := effectiveHeightBound_of part1n.2.2.2.2.2.1 MumfordTateComplexityBound.G5n_holds

structure Rest : Prop where
  top : EffectiveTheoremFromIntermediates
  good : EffectiveGoodLevel
  es2 : P.ThetaQuotientEstimate
  der : P.ThetaDerivativeOfInputs
  thetaQuotientAlgebraicityOfInputs₂ : P.ThetaQuotientAlgebraicityOfInputs
  pkg : P.ThetaPackageOfInputs
  cnt : PointCountBound
  lemN : LemNn
  cut : Q.SmallRelationsSuffice
  eqn : Q.ThetaEquationsOfInputs

end SiegelEffective.J
