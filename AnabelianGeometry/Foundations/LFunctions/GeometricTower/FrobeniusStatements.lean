import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

def ConstantsGaloisStable₂ : Prop := ∀ (p : ℕ) (K : Type) [Field K] (σ : HE.GK K) (x : HE.Cl K),
  x ∈ kk p K → σ x ∈ kk p K

def ExF : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
  [Algebra ka K], p.Prime → B.IsFunField ka K →
  ∃ σ : HE.GK K, ∀ c ∈ kk p K, σ c = c ^ Nat.card ka

def ConstantExtensionGaloisStable : Prop := ∀ (p : ℕ) (K : Type) [Field K] (σ : HE.GK K) (x : HE.Cl K),
  x ∈ LL p K → σ x ∈ LL p K

end FrobeniusTowerRestriction
end G
end PadicSections
