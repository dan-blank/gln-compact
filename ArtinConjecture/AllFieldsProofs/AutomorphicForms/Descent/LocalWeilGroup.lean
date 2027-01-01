import ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.MatchingRelations
import ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import ArtinConjecture.SolubleLayers.Core.Chain
import ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LocalCorrespondenceExists
import ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.TowerOfLevels
import ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralCharacterValues
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.ReverseCharpoly
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Matching
import ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedParameters
import ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.AllLayers
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.EmbeddingsOverPlaces
import ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.StrongMultiplicityOne
import ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.Uniformizers
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
import ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.ArchimedeanCharacters
import ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
import ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
import ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.WeilGroupImage
import ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.RestrictionInduction
import ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.AbelianRepresentations
import ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveExtension
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalModel
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.EulerFactorMultisets
import ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalComponent
import ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.GammaDeterminesFactors
import ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorComparison
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Twist
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Dual
import ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateLocal
import ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
import ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterTriviality
import ArtinConjecture.GaloisFields.Adeles.HeckeCharacterExtension.IdeleSplitting
import ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.TopAssembly
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.SphericalExistence
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.Implication
import ArtinConjecture.GaloisFields.Statements.CohomologyModel.PairingHeckeAdjoint
import ArtinConjecture.GaloisFields.Families.FactorPermutation.ActionOnPlaces
import ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicRingHomUniqueness
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.IsobaricParameters
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
import ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
import ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.RestrictedRankOne
import ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.Reordering
import ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.CharacterContinuity
import ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Families
import ArtinConjecture.SolubleLayers.LinearMethod.LinearConditions
import ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.AbstractAxis
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Value
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.ConjugatePlaceForms
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.HodgeStarRatio
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.GaussIntegral
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Transport
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Values
import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzFunctionalEquation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UnramifiedOrbitMaps
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TensorEstimate
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Hadamard
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.Desc.Match
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Data NumberField Matrix
open LocalCorrespondence (WD lf LF)
open LocalCorrespondence.LF (deg nrm)

variable {N : Type} [Fintype N] [DecidableEq N]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem unrAt_of_same {K : Fld} [NumberField K] {ρ : Rep p n} (hr : IsRep K ρ) {Q Q' : Ideal Zb} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal)
    (e : Q'.under (𝓞 K) = Q.under (𝓞 K)) (h : RegularReciprocity.St.UnrAt K Q ρ) : RegularReciprocity.St.UnrAt K Q' ρ := by
  obtain ⟨g, hg, eg⟩ := (ArtinSoluble.R.Construct.samePl_iff (A := K) (w := ⟨Q', hQ'⟩) (v := ⟨Q, hQ⟩)).1 e
  intro s hs
  have m' : s ∈ (⟨Q', hQ'⟩ : ArtinSoluble.QPlace).I := hs.1
  rw [← eg] at m'
  have m : g⁻¹ * s * g ∈ Ine Q := ArtinSoluble.QPlace.mem_I_smul.1 m'
  have mk : g⁻¹ * s * g ∈ Gal K := mul_mem (mul_mem (inv_mem hg) hs.2) hg
  have k : ρ (g * (g⁻¹ * s * g)) = ρ g := by rw [hr.1 g hg _ mk, h _ ⟨m, mk⟩, mul_one]
  rw [show g * (g⁻¹ * s * g) = s * g by group, hr.1 s hs.2 g hg] at k
  exact mul_eq_right.1 k

end ThetaMeasures.Desc.Match
