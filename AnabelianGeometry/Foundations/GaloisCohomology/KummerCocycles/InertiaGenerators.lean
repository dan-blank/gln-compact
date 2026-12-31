import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.KummerCharacterContinuity
import AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenKernels
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.CrossedMaps
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.DualFamily
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.CuspStabilizers
import AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesisTransport
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.ResiduesOfRoots
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.TowerAutomorphisms
import AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.RootsOfUnityResidues
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open GenusZeroPrimeToP B HR

variable {k' : Type} [Field k'] [IsAlgClosed k']

def AreInertiaGenerators (l : ℕ) {n : ℕ} (b : Fin n → Option k') (x : Fin n → HR.MarkedLineGaloisGroup l b) : Prop :=
  ∀ i, ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS b),
    twOverSet k' (RatFunc k') {V | HR.OverPt (b i) V} _ W.1 ∧
    (Subgroup.zpowers (x i)).topologicalClosure = twStab W

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
