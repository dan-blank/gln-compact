import ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
import ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianPlaceComparison.Main
import ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateComponents.Main
import ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinSoluble.X.ConductorStepBounds.Bd
open NumberField Filter Matrix ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGaloisProofs.e_l1c
open LocalCorrespondence (lf WD)
open ArtinGalois.ConverseMainTheoremsReduction (Bdd)

structure ConductorBoundInputs : Prop where
  main : ArtinGalois.LocalGlobalCompatibilityInputs.Main
  base : ArtinGalois.BaseChangeIntermediate.Base
  ops : ArtinGalois.E.Ops
  loc : ArtinGalois.DeligneLocalConstants.Loc
  gam : ArtinGalois.E.FunGam
  sum : ArtinGalois.BaseChangeIntermediate.FunSum
  e22 : ArtinGalois.E.ParameterEqOfGammaFactorEq
  chars : ArtinGalois.AbelianExtensionCharacters.StepChars
  conj : ArtinGalois.AbelianExtensionCharacters.Conj
  wa : ArtinGalois.EL.WDa
  wb : ArtinGalois.EL.WDb
  wc : ArtinGalois.EL.WDc
  rk : ArtinGalois.FamilyRanksAndTraces.Ranks
  l2c : ArtinGalois.BaseChangeIntermediate.L2c

variable {x y : LocalCorrespondence.LF} {n m : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def Pure (V : WD x n) : Prop := ∀ t : ℝ, 0 < t → mult V (normQuasiCharacter (t : ℂ)) = 0

variable (I : ConductorBoundInputs)
include I

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
include L

end ArtinSoluble.X.ConductorStepBounds.Bd
