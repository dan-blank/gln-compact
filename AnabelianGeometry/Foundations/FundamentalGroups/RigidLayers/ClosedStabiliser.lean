import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniLayerStabilizer

open B IntermediateField
open scoped Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem stab_closed (hA : Algebra.IsAlgebraic L A) (W : towerPlace k L A l S) :
    IsClosed (twStab W : Set (towerGaloisGroup₂ k L A l S)) := by
  have : Algebra.IsIntegral L (twT k L A l S) := inferInstance
  have hset : (twStab W : Set (towerGaloisGroup₂ k L A l S)) =
      ⋂ a : twT k L A l S, {σ : towerGaloisGroup₂ k L A l S | σ a ∈ W.1 ↔ a ∈ W.1} := by
    ext σ; simp [twStab]
  rw [hset]
  refine isClosed_iInter fun a => ?_
  have hopen : ∀ P : Set (twT k L A l S), IsOpen {σ : towerGaloisGroup₂ k L A l S | σ a ∈ P} := by
    intro P
    rw [isOpen_iff_forall_mem_open]
    intro σ hσ
    refine ⟨σ • (MulAction.stabilizer (towerGaloisGroup₂ k L A l S) a : Set (towerGaloisGroup₂ k L A l S)), ?_,
      (stabilizer_isOpen_of_isIntegral a).smul σ, ⟨1, Subgroup.one_mem _, mul_one σ⟩⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have hτa : τ a = a := hτ
    show (σ * τ) a ∈ P
    rw [AlgEquiv.mul_apply, hτa]; exact hσ
  by_cases ha : a ∈ W.1
  · simp only [ha, iff_true]
    convert (hopen {b | b ∉ W.1}).isClosed_compl using 1
    ext σ; simp
  · simp only [ha, iff_false]
    convert (hopen (W.1 : Set (twT k L A l S))).isClosed_compl using 1
    ext σ; simp

end FrattiniLayerStabilizer
end G
end PadicSections
