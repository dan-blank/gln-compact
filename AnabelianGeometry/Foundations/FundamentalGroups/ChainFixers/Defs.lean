import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.MoebiusCoordinate
import AnabelianGeometry.Foundations.FundamentalGroups.CuspInertia.CanonicalCuspElements
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.CuspGroupInvariance
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.InnerInertia
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.DataAtGoodPlace
import AnabelianGeometry.Foundations.NumberFields.GoodPlaces.UnitAlmostEverywhere
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace ChainFixerTower

open MoebiusChainField HR

variable {k : Type} [Field k]

def fx (l : ℕ) {n : ℕ} (a : Fin n → Option k) (z : AlgebraicClosure (RatFunc k)) :
    Subgroup (MarkedLineGaloisGroup l a) where
  carrier := {σ | ∀ hz : z ∈ (MarkedLineTower l a : IntermediateField _ _), σ ⟨z, hz⟩ = ⟨z, hz⟩}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ hz
    change σ (τ ⟨z, hz⟩) = _
    rw [hτ hz, hσ hz]
  inv_mem' := by
    intro σ hσ hz
    have h := hσ hz
    calc σ⁻¹ ⟨z, hz⟩ = σ⁻¹ (σ ⟨z, hz⟩) := by rw [h]
      _ = ⟨z, hz⟩ := σ.symm_apply_apply _

end ChainFixerTower

open ChainFixerTower MoebiusChainField HR

end G
end PadicSections
