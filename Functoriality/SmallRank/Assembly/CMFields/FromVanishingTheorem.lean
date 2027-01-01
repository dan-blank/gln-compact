import Mathlib
import Functoriality.SmallRank.Statements.CuspForms.Statement
import Functoriality.SmallRank.Assembly.CMFields.FontaineMazurFromComparison
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularityLemmas
import Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RankTwoSystems
import Mathlib.GroupTheory.Torsion
import Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.CharacterWeights
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.GlobalRingFibre
import Functoriality.SmallRank.Assembly.LiftingOverCMFields.DegreeShiftingSplit
namespace ModularityOverCMFields
structure Ends : Prop where
  main : Main
  mainZ : HasseWeilCMField
  mainCond : FunctionalEquationConductorCMField
  auxiliaryCompatibilityDatum : EllipticLocalGlobalCompatibility
  modLift : ModLift
  modLift0 : ModularityLiftingWithoutRamanujan
  modLiftF : ModularityLiftingOrdinaryNoGenericity
  galCM : GaloisRepWeightZeroCMField
  weightZeroGaloisRepCM₂ : WeightZeroGaloisRepCM
theorem endsOfVan (v : MiddleDegreeVanishing.Van) : Ends := by
  obtain ⟨a1, a3, a4, a5, a6, a7, a8⟩ := main_results_of_degreeShifting (LocalGlobalTorsion.degreeShiftingUniform_of_unramified (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing v))
  have b3 := fontaineMazur_of_vanishing v
  obtain ⟨c2, c3⟩ := freeOfVan v
  exact ⟨a1, a4, a5, a6, a7, b3, c2, a8, c3⟩
theorem main_theorems_of_comparison (b : UniformisedCohomology.Main) : Ends := endsOfVan (MiddleDegreeVanishing.vanishing_of_comparison b)
end ModularityOverCMFields
