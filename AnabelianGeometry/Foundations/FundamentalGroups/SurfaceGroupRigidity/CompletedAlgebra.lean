import Mathlib
import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.FunctionalEquation
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.CoefficientRings
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.SkewTerms

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

variable {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A]
def PadicIntAdjoin₂ (z : Kb l) : Subring (Kb l) := (Algebra.adjoin ℤ_[l] {z}).toSubring
variable {F : Type} [Group F] [TopologicalSpace F]
end OuterAction₂
end G
end PadicSections
