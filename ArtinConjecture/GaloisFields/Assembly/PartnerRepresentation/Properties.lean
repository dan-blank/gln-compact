import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Value
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.ConjugatePlaceForms
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.HodgeStarRatio
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.GaussIntegral
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Transport
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Values
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzFunctionalEquation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UnramifiedOrbitMaps
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TensorEstimate
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Hadamard
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple
import ArtinConjecture.GaloisFields.AutomorphicForms.Towers.FieldLemmas
import Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
import ArtinConjecture.GaloisFields.NumberFields.LargeField.Monotone
import ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.CyclotomicFixed
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
set_option autoImplicit false

theorem ArtinGalois.J3.partnerB2_holds : ArtinGalois.J3.PartnerB2 := by
  unfold ArtinGalois.J3.PartnerB2
  intro B Δ
  have hcd0 := ArtinGalois.BNodes18.conjDistinctR0_holds
  have hcdw := ArtinGalois.BNodes23.conjugatesDistinctOfInertia_holds ArtinGalois.BNodes23.inertiaG_holds
  have hAC : ArtinGalois.BNodes16.AntiCyc := ArtinGalois.BNodes21.anticyclotomicOfNonInvariant_holds
    (ArtinGalois.BNodes21.nonInvariantOfIndependent_holds ArtinGalois.BNodes21.cycOne_holds ArtinGalois.BNodes21.indep2_holds)
  have hAR : ArtinGalois.BNodes18.AntiCycRank1 := ArtinGalois.BNodes21.anticyclotomicRankOneOfRankTwo_holds ArtinGalois.BNodes21.quadraticRankTwo_holds ArtinGalois.BNodes21.cycPlus_holds
  have hLam : ArtinGalois.BNodes.Lam := ArtinGalois.AutomorphyLiftingGlobalData.l_lam_holds (ArtinGalois.AutomorphyLiftingGlobalData.l_abs_holds ArtinGalois.AutomorphyLiftingGlobalData.lamUnit_holds)
  exact
    { c1 := ArtinGalois.BNodes2.totallyComplexNotCMClaims_holds Δ.d1
      c2 := ArtinGalois.BNodes2.splitUnramifiedFieldClaims_holds Δ.d1 Δ.d2
      c6 := ArtinGalois.BNodes2.dihedralStepTotallyRealClaims_holds B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6
      c7 := ArtinGalois.BNodes2.twoStepTowerUnramifiedClaims_holds B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7
      c8 := ArtinGalois.BNodes.seed_holds ArtinGalois.Data.b1_1_holds B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7 Δ.d8
      c9 := (ArtinGalois.BNodes2.largeFieldClaims_holds (fun p _ T T' Fs hT => ArtinGaloisProofs.tower.tower_field_exists p T T' Fs hT)
        B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7 Δ.d8).2 Δ.d9
      c11 := ArtinGalois.AutomorphyLiftingGlobalData.limitPrimeGoodness_holds B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7 Δ.d8 Δ.d9 Δ.d10 Δ.d11
      b2_3 := ArtinGalois.BNodes2.globalDataAuxiliaryProperty_holds B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7 Δ.d8 Δ.d9 Δ.d10
      b2_4 := ArtinGalois.BNodes28.largeImageOddComplexConjugation_holds hLam (ArtinGalois.BNodes19.irreducibleOfConjugatesDistinct_holds hcd0 hcdw)
        (ArtinGalois.BNodes28.oddComplexConjEigenvalueOfDistinct_holds hcd0 hcdw ArtinGalois.BNodes2.globalDataAuxiliaryProperty_holds ArtinGalois.BNodes6.i9Onto_holds)
        ArtinGalois.BNodes2.globalDataAuxiliaryProperty_holds hAC hAR ArtinGalois.BNodes6.i9Onto_holds
        B.p Δ.d1 Δ.d2 Δ.d3 Δ.d4 Δ.d5 Δ.d6 Δ.d7 Δ.d8 Δ.d9 Δ.d10 }
