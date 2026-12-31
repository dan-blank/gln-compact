import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Statements

namespace PadicSections
namespace G

def TowerFrobeniusLiftExists : Prop :=
  ∀ (l : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K],
    IsGalois K (M ka K l) → B.IsFunField ka K → ∃ φ : Gal ka K l, ActsAs ka K l φ 1

end G
end PadicSections
