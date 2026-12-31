import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

def ExF : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
  [Algebra ka K], p.Prime → B.IsFunField ka K →
  ∃ σ : HE.GK K, ∀ c ∈ kk p K, σ c = c ^ Nat.card ka

end FrobeniusTowerRestriction
end G
end PadicSections
