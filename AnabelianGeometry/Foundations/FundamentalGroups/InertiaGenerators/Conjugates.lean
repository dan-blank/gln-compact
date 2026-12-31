import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.CyclicClosure
import AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Continuity
import AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CanonicalGeneratorConjugation
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone
import AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.ValuationSubringTransitivity
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorsOverPlace

open B FrattiniFrame CyclicSubgroupClosure

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def HasY (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l b : ℕ)
    (S : Set (HPlace k L)) : Prop :=
  ∀ (W : towerPlace k L A l S), twOverSet k L S _ W.1 →
    ∀ (V : HPlace k L), W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
      ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1

variable (hT : twTowHyp k L A l S) {b : ℕ} (hY : HasY k L A l b S) {z : ℕ → k} (hz : twRoots k l z)
include hT hY hz

end CanonicalGeneratorsOverPlace
end G
end PadicSections

end
