import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush
import AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def BaseChangeFunctionFieldExists : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A], IsAlgClosed k → IsFunField k L → IsAlgClosed A →
    Algebra.IsAlgebraic L A →
    ∃ (F : Type) (_ : Field F) (_ : Algebra A F) (_ : Algebra L F), IsBaseChangeFunctionField k L A F

end G
end PadicSections
