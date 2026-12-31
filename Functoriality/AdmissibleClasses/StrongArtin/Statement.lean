import Functoriality.Icosahedral.AdmissibleExactness
open NumberField Filter MeasureTheory
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P.V
open IcosahedralArtin
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂ Sol PrimeCyclicTowerLe)
open CMBaseChange (Unr Sys LocalBaseChangeRelation heckeCharIsobaric)
open IcosahedralArtin.A (BaseChangeInputs AllR IcosahedralFields IsIrreducibleNonsoluble orderModFixingSubgroup valueByOrder fo IsPrimitiveRootOfFrobeniusOrder IsAutomorphicRankTwo IsAdjointTypeGL3 adT res symmetricSquareEulerFactor LowRankUnitarySumFacts NormFromSatakeQuotients QuinticAuxiliaryCondition D2 NBt FieldProperties Res Gen A5EmbedsInPGL2 TateLiftingIcosahedral IrreducibleCharactersInRing)
open IcosahedralArtin.Cv (ArchFE5 InfinitesimalCharacterZeroFamily PureTensorGauge CauchySchwarzConvergenceZero CauchySchwarzConvergenceTwo ArchimedeanEquationOfGlobal CuspidalTypeSupercuspidal ConverseTheoremGL5)
open RankinSelbergTheory (ArchimedeanGL₃)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
open IcosahedralArtin.B (AdmissibleSelfDualDescent)
variable (𝒜 : Fld → Prop)
def AllG (P : ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ), IcosahedralFields k ρ → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [Fact (𝒜 k)] (ρ : Gal k →* Mat 2 ℂ) (I : IcosahedralFields k ρ), IsIrreducibleNonsoluble ρ → Unr k I.L → P k ρ I
def Rest : Prop := AllG 𝒜 fun k _ _ I => ∃ A B : CF k, A ≠ B ∧ A.rk + B.rk = 6 ∧ ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 ∧
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) ∧
  ∀ P hP, SphI {A, B} (PolarisedDeformation.pt k P hP).v ∧ SolubleTowers.MatchesSatakeAt {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) P hP
end AdmissibleClasses.P.V
