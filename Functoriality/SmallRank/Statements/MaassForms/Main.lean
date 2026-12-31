import Functoriality.SmallRank.Statements.MaassForms.HypothesisBundles
import Functoriality.SmallRank.Statements.MaassForms.RealPlace
import Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02
namespace MaassForm.SelbergRamanujanHypotheses
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison SymplecticTransfer WhittakerFunctionals
section A
variable {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀)
structure PrintedTransferHypotheses : Prop where
  real : InXi' n ∧ InKFin n ∧ HarishChandraDiscreteSeriesCusp n ∧ XiLow n
  glob : InVol G.m ∧ InSpec G.m ∧ E2Siegel K.K {v₀} ∧ FlathLocalFactorGL K.K {v₀} n ∧ InSpecL' G.l ∧
    InFourier G.ψ G.l ∧ IsEps G.C G.M G.ε ∧ EisensteinContinuation.D.InAdmL G.l
  loc : E6Satake K.K n ∧ SphericalWhittakerProperties K.K n ∧ GenericAtAllFinitePlaces K.K n ∧ ∀ v : Pf K.K {v₀},
    CasselmanCriterionGL v.1 ∧ CasselmanCriterionLevi v.1 n ∧ InIrrAdm v.1 ∧
    ∀ 𝔣 : SymplecticTransfer.Fam n v.1, CasselmanShalikaGL 𝔣 (G.ψ.loc v) ∧ SunFourierJacobiUniqueness (G.M v) 𝔣
  fac : LBasic G.ψ G.m G.σ0 G.ℒ ∧ InGamMul G.ψ G.m G.σ0 G.ℒ
structure AuxiliaryAutomorphicHypotheses : Prop where
  bdd : InCuspBdd G.m ∧ InBddL G.l
  flath : FlathFactorizationSp G.ψ G.m ∧ E4Spec K.K {v₀} n ∧ FlathUniquenessGL G.ψ G.l ∧ FlathFactorisation G.ψ G.m G.σ0
  wh : WhittakerUniqueness G.ψ n ∧ WhittakerFactorisation G.ψ G.m G.σ0
  ck : GenericExponentBound G.ψ G.m G.σ0 ∧ CasselmanShalikaSp G.ψ G.m G.σ0 G.ℒ
  bern : ∀ v : Pf K.K {v₀}, BernsteinCentreOfBlock n v.1 ∧ InSupp n (G.ψ.loc v)
  rs : RankinSelbergFunctionalEquation G.ψ G.m G.σ0 G.ℒ G.l
  sym : ∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ
end A
structure Assembled (X : ExplicitHypotheses.Model) : Prop where
  A : ∀ K n lam v₀ h1 h2 h3, AuxiliaryAutomorphicHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  gl2 : (∀ v₀, GL2CuspidalSpectrumDiscrete RatAsTotallyRealField.K {v₀}) ∧ (∀ v₀, GL2CuspidalDiscreteInnerProduct RatAsTotallyRealField.K {v₀}) ∧ RealVec X.D
end MaassForm.SelbergRamanujanHypotheses
