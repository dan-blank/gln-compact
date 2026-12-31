import Functoriality.Icosahedral.ProjectiveImageA5
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField Filter MeasureTheory
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.B
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers (HasFiniteLevel₅ Chf MatchesAlmostEverywhere₂ Sol PrimeCyclicTowerLe)
open CMBaseChange (Unr Sys LocalBaseChangeRelation heckeCharIsobaric)
open IcosahedralArtin.A (BaseChangeInputs AllR IcosahedralFields IsIrreducibleNonsoluble orderModFixingSubgroup valueByOrder fo IsPrimitiveRootOfFrobeniusOrder IsAutomorphicRankTwo IsAdjointTypeGL3 adT res symmetricSquareEulerFactor LowRankUnitarySumFacts NormFromSatakeQuotients QuinticAuxiliaryCondition D2 NBt FieldProperties Res Gen A5EmbedsInPGL2 TateLiftingIcosahedral IrreducibleCharactersInRing)
open IcosahedralArtin.Cv (ArchFE5 InfinitesimalCharacterZeroFamily PureTensorGauge CauchySchwarzConvergenceZero CauchySchwarzConvergenceTwo ArchimedeanEquationOfGlobal CuspidalTypeSupercuspidal ConverseTheoremGL5)
open RankinSelbergTheory (ArchimedeanGL₃)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct)
def AdmissibleSelfDualDescent : Prop := ∀ (k : Fld) [NumberField k] (A : Cusp k (Fin 3)) (a : AutomorphicTensorProduct.Pl k → ℂ) (f : ℂ → ℂ), A.Unitary → A.dual = A →
  (∀ v, (A.loc v).Sph ∧ sat (A.loc v) = {a v, 1, (a v)⁻¹} ∧ ‖a v‖ = 1) → (∃ v, a v = 1) →
  Differentiable ℂ f → RankinSelbergTheory.Poly f → f 1 ≠ 0 →
  (∀ s : ℂ, 1 < s.re → HasProd (fun v : AutomorphicTensorProduct.Pl k => (symmetricSquareEulerFactor (a v) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (f s / (s - 1))) →
  ∃ π₁ π₂ : Cusp k (Fin 2), π₁.Unitary ∧ π₂.Unitary ∧
    ∀ᶠ v in cofinite, tens (sat (π₁.loc v)) (sat (π₂.loc v)) = {a v, 1, 1, (a v)⁻¹}
def AllG (P : ∀ (k : Fld) [NumberField k] (ρ : Gal k →* Mat 2 ℂ), IcosahedralFields k ρ → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] [Fact (SolubleTowers.Adm k)] (ρ : Gal k →* Mat 2 ℂ) (I : IcosahedralFields k ρ), IsIrreducibleNonsoluble ρ → Unr k I.L → P k ρ I
def Rest : Prop := AllG fun k _ _ I => ∃ A B : CF k, A ≠ B ∧ A.rk + B.rk = 6 ∧ ipI {A, B} (heckeCharIsobaric (Hecke.one k)) = 0 ∧
  MatchesAlmostEverywhere₂ {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) ∧
  ∀ P hP, SphI {A, B} (PolarisedDeformation.pt k P hP).v ∧ SolubleTowers.MatchesSatakeAt {A, B} (fun g => valueByOrder 6 (-2) 0 1 (orderModFixingSubgroup I.L g)) P hP
end IcosahedralArtin.B
