import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.Statements.FreeGroups.InjectiveDerivation

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
abbrev TowerPlaceOfMarkedLine : Type := towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)
def TowerPlaceLiesOverPoint (x : Option (HE.Cl K)) (P : TowerPlaceOfMarkedLine l a) : Prop := twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt x V} _ P.1
def D3 (i t j : Fin n) : Prop := i ≠ t ∧ t ≠ j ∧ i ≠ j
end
end PuncturedLineSections
end G
end PadicSections
