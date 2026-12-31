import Functoriality.SmallRank.Statements.MaassForms.RealPlace
import Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Functoriality.SmallRank.AutomorphicForms.MaassForms.GreenFormula
import Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses02
import Functoriality.SmallRank.AutomorphicForms.MaassForms.SphericalVectors
import Functoriality.SmallRank.PadicGroups.Decompositions.IwasawaIntegration
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.CompactCoefficientsCuspidal
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
import Functoriality.SmallRank.RealGroups.Symplectic.WhittakerFunctions
import Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SeparationLemma
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
import Functoriality.SmallRank.RealGroups.Symplectic.KostantConvexity
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CanonicalLifts
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UniquenessOfSolutions
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Convolution
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnfolding
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspFormProjection
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FredholmFiniteness
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentOrbits
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ReductionTheory
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.RapidDecay
import Functoriality.SmallRank.Statements.MaassForms.ModerateGrowth
import Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.InducedRepresentation
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Adequacy
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CongruenceSubgroupCharacter
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting

namespace LocalLiftingRing
theorem liftingRingHypotheses_of_laws {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : LiftingRingHypotheses D :=
  ⟨A.alg, goodLoc, tm, L, K, largeEx, connUnr (curve (funFam A.alg))⟩
theorem univ_exists (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l))
    (fE : FiniteDimensional ℚ_[l] E) (fk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (o : Over E (loc k P) ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUniv E (loc k P) ρb R ρ :=
  univEx l n E _ ρb fE (goodLoc l k P Fact.out fk hP) o
theorem crit' {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.Crit D :=
  crit (funFam A.alg) goodLoc (liftingRingHypotheses_of_laws L K).si
theorem latticesConnectOverExtension_of_laws {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) : T.LatticesConnectOverExtension D := latticesConnectOverExtension_of_laws₂ A.alg goodLoc L (liftingRingHypotheses_of_laws L K).si
end LocalLiftingRing
