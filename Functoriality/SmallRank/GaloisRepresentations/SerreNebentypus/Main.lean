import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.UnramifiedField
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.Main
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryLiftDeterminant
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusCharacter
open Se
variable {l : ℕ} [Fact l.Prime]

lemma norm_eps (g : G) : ‖eps l g‖ = 1 := by
  have h0 : eps l g = (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := rfl
  rw [h0, PadicAlgCl.norm_extends]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

end TotallyRealModularity.NebentypusCharacter

end
end
