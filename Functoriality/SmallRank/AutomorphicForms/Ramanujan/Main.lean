import Functoriality.SmallRank.AutomorphicForms.Ramanujan.ExtremalShift
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.DescentFromLifts
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.TensorPowers
import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.TwistParameters
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.LiftExponents
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.SquareIntegrableCoefficients
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.CasselmanCriterion
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Functoriality.SmallRank.Statements.Ramanujan.AlgebraicFormsSoluble
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
import Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Functoriality.SmallRank.Statements.IndependentRestatements.CuspFormsGLn
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.LargePowerSum
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.ConverseFromLocalDominance
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.TwistDominance
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.FinitePlaceExponent
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.PoleAtOne
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.UOperatorEigenvalues
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.EntireOnLines
import Functoriality.SmallRank.LFunctions.UnitaryConverse.IrreducibleWhittakerModels
import Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Functoriality.SmallRank.LFunctions.NonVanishing.Main
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.NoLocalPole
import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.PrescribedUnitaryCharacter
import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.MultisetPairingHall
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.PrescribedComplexComponent
import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.CyclicSubspaces
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.HilbertSpaceCoefficient
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.LocalIntegralHolomorphy
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialSections
import Functoriality.SmallRank.Parts.Part04
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GaugeIntegrability
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.AlgebraOfPairs
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.InductionForPairs
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialBounds
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementSections
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ConvolvedKernels
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.Majorants
import Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GodementStepBounds
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.HeightsAndGauge
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.HolomorphicWhittakerFamilies
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.TotallyComplexExponents
section
open NumberField Filter
namespace CyclicBaseChange
open TotallyRealFunctoriality (ofUnitaryCusp)
namespace Top
theorem o3 : TotallyRealFunctoriality.FunctorialityHypotheses := (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).op4.op3
theorem o2 : TotallyRealFunctoriality.FunctorialityClauseHypotheses := o3.op2
theorem inn : AutomorphicTensorProduct.In := o2.core.gl
theorem hy : TotallyRealFunctoriality.TemperednessDescent.Hy := ⟨inn, o2.sch, TotallyRealFunctoriality.v4, o2.toOp1.bcN, o2.smF, TotallyRealFunctoriality.inf4 inn o2.mb, CMBaseChange.t4F o2.core o2.tt2, o2.t4i, RankinSelbergTheory.Main.ms⟩
theorem sh0 : ExtremalShiftBound := CyclicBaseChange.sh0 inn
theorem sym : Sym := CyclicBaseChange.symS inn
theorem sh : Sh := CyclicBaseChange.sh sh0 sym
theorem exE : ExE := CyclicBaseChange.exE inn
theorem delT : ExponentBelowHalfExists := CyclicBaseChange.delT inn
theorem pow : Pow := CyclicBaseChange.pow inn
theorem tGx : TGx := CyclicBaseChange.tGx LocalLanglandsCorrespondence.Top.tensor.1 LocalLanglandsCorrespondence.Top.tensor.2
theorem invF : FiniteExponentInvariance := CyclicBaseChange.invF o2.sch o2.t3F
theorem invI : InfiniteExponentInvariance := CyclicBaseChange.invI inn (CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement o2.mb)
theorem cls : Cls := CyclicBaseChange.cls inn sym sh delT pow
theorem t4S : T4S := CyclicBaseChange.t4S hy
theorem bdDn : BdDn := CyclicBaseChange.bdDn hy
theorem pInf : TemperedOfCongruentAtInfinity := CyclicBaseChange.pInf hy tGx cls invF invI t4S bdDn
theorem pFin : TemperedOfCongruentAtFinitePlace := CyclicBaseChange.pFin hy tGx cls invF invI t4S bdDn
end Top
theorem ramAlg : RamAlg := by
  rintro F _ _ h f ⟨τ, l, hl, c⟩
  obtain ⟨k, _, σ, pl, tr, -, -, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  refine M.tmp (Top.pInf k tr π ⟨τ.comp (σ : k →+* F), fun a ha b hb => ?_⟩)
  have e : exI (τ.comp (σ : k →+* F)) (ofUnitaryCusp π) = l.map (·.re) := congrArg _ (M.inf τ l hl)
  rw [e] at ha hb
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  simpa using c x hx y hy
end CyclicBaseChange
end
section
open NumberField
namespace CyclicBaseChange
open SolvableCase
namespace SolvableCase
theorem O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh
theorem I : AutomorphicTensorProduct.In := O.core.gl
theorem hx : TotallyRealFunctoriality.MbX := ArchimedeanWhittakerTheory.cm_exact_gamma_product_of_general O.mb
theorem hB : ArchimedeanWhittakerTheory.R.BlockParameterFunctionalEquation := TotallyRealFunctoriality.archB_of O.ab
theorem hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete := O.op4.ac
end SolvableCase
end CyclicBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
open TotallyRealFunctoriality (ofUnitaryCusp)
variable {F : Type} [Field F] [NumberField F]
theorem ConjugateCuspForm.infinite_finitePlace_type : Infinite (Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)
end CyclicBaseChange
end
end
namespace CyclicBaseChange
namespace Top
theorem nonunitaryTensorDominance_holds : NonunitaryTensorAtSplitPrincipalSeries := CyclicBaseChange.nonunitaryTensorDominance_of_tensorDominance o2.core (CMBaseChange.w2I o2.core o2.tt2)
  (tensorProductWithDominance_holds inn CMBaseChange.comb (CMBaseChange.ex2 inn) (CMBaseChange.local_LFactor_poles inn) (converse_with_dominance_of_localDominance locDom))
theorem exponentDictionary_holds : ExponentDictionary := CyclicBaseChange.exponentDictionary_of_supercuspidal inn o2.sch
theorem upX : UpX := CyclicBaseChange.upX o2.sch o3.recT o2.smF o2.recS o3.X2'
theorem redP : PrincipalSeriesReduction := CyclicBaseChange.principalSeriesReduction_holds o2.core hy (CMBaseChange.principalSeriesOverTower_of_core o2.core (AutomorphicTensorProduct.own o2.core))
theorem topC : FinitePlaceExponentLeOfAE := CyclicBaseChange.finitePlaceExponentLeOfAE_holds inn redP upX exponentDictionary_holds (splitPlaceExponentBound_holds inn (AutomorphicTensorProduct.finalT1 o2.core) sh nonunitaryTensorDominance_holds)
end Top
end CyclicBaseChange
namespace CyclicBaseChange
theorem ramanujanTemperedOfSquareIntegrableCoefficient_holds : RamanujanTemperedOfSquareIntegrableCoefficient := ramanujanTemperedOfSquareIntegrableCoefficient_of_finite Top.pFin
theorem boundU' : HeckeUEigenvalueBound := boundU Top.inn Top.tGx (ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE) Top.exponentDictionary_holds Top.topC
end CyclicBaseChange
namespace CyclicBaseChange
namespace Top
theorem mb : TensorProductLocalParameters.StrongMultiplicityOnePair := CMBaseChange.ArchimedeanSeparation.aux_statement_of_cm_statement o2.mb
theorem twist_tempered : TwistsTempered := CyclicBaseChange.twist_tempered_of_infinite_places pInf
theorem nonvanishingUnramifiedCM_holds : NonvanishingUnramifiedCM := nonvanishingUnramifiedCM_of_order (nonvanishingUnramifiedCMOrder_of_lift entire_on_every_line (tLift3 pInf o2.sch o2.smF)) (genD inn)
theorem nVX : NonvanishingEvenCM := CyclicBaseChange.nVX inn AutomorphicTensorProduct.fl nonvanishingUnramifiedCM_holds (chiT (SolubleTowers.extC SolubleTowers.extA))
theorem sumI : ComplexExponentsAdd := CyclicBaseChange.complexExponentsAdd_of_split o2.core ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds (complexExponentsAddSplit_holds o2.core sym sh delT
  (zeroX2 o2.core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds inn) RankinSelbergTheory.PoleAnalysis.poleG2 mb twist_tempered o2.sch o2.t3F o2.smF) (zeroMirrorImage_of_inputs inn mb twist_tempered o2.smF o2.sch) nVX)
theorem topI : InfinitePlaceExponentBound := CyclicBaseChange.topI inn (AutomorphicTensorProduct.finalT1 o2.core) sh sumI
end Top
theorem boundInf2' : InfinitePlaceBoundTowardRamanujan := boundInf2 Top.hy model Top.tGx (ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE) Top.topI
end CyclicBaseChange
namespace CyclicBaseChange
theorem V.l2_converse_at_infinity : V.ArchimedeanTemperedConverse := V.archimedeanTemperedConverse_holds (fun 𝕜 _ => ⟨V.smallLowerBlockVolume_holds 𝕜, V.hold 𝕜, V.kFiniteCoefficientDecay_holds 𝕜, V.langlandsLimitAgainstDecay_holds 𝕜, V.zer 𝕜⟩) V.hilEx V.invariantProbMeasureUnique_holds V.mem
end CyclicBaseChange
namespace CyclicBaseChange.I
theorem hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula := by open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections in exact iwasawaMeasureFormula_holds
theorem auxiliaryRamanujanStatement_holds : PGF := pGF hI
theorem sb : SB := sB hI auxiliaryRamanujanStatement_holds (gS hI)
theorem sp : Span := span hI auxiliaryRamanujanStatement_holds pGD compactPolynomialStatement_holds (gS hI) sb
theorem g2 : GT2 := gT2 hI
section
variable (p : PI)
include p
theorem irr' : Irr := irr hI compactPolynomialStatement_holds sb g2 p (van hI g2) sp
theorem gj1 : GJ1 := gJ1 hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds sb g2 p sp (irr' p) (tate hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds)
theorem loc' : Loc := loc auxiliaryRamanujanStatement_holds sb (gj1 p) (gJ2 hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds sb g2 p sp (irr' p) (tate hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds) (gj1 p) (ana compactPolynomialStatement_holds)) (recT hI) hI
theorem finite_part_vanishes_to_pole_order_of_link (d : PadL) (l : WhittakerSumOfKFiniteProducts) : FinitePartVanishesToPoleOrder :=
  trueZ_of hI auxiliaryRamanujanStatement_holds sb (loc' p) d (tC hI) (link facOp sb (irr' p) l) (globI hI g2)
end
end CyclicBaseChange.I
namespace CyclicBaseChange.I
theorem pi' : PI := pI hI auxiliaryRamanujanStatement_holds compactPolynomialStatement_holds sb
theorem irrAll : Irr := irr' pi'
theorem locAll : Loc := loc' pi'
theorem link1' : WhittakerSumOfKFiniteProducts := link1 hI ArchimedeanWhittakerTheory.Ker.kerT coefB facOp compactPolynomialStatement_holds sb g2 pi' sp irrAll
theorem linkAll : Link := link facOp sb irrAll link1'
end CyclicBaseChange.I
namespace CyclicBaseChange
theorem finite_part_vanishes_to_pole_order : FinitePartVanishesToPoleOrder := I.finite_part_vanishes_to_pole_order_of_link I.pi' (I.padL I.hI) I.link1'
end CyclicBaseChange
namespace CyclicBaseChange.I
theorem tz (k : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField.IsTotallyComplex k] : CyclicBaseChange.C.CriticalStripHolomorphy k :=
  totallyComplex_exponent_statement_of_bounds hI auxiliaryRamanujanStatement_holds sb locAll (padG hI) (holomorphy_in_exponents hI) har tCG linkAll (globR hI g2) k
end CyclicBaseChange.I
