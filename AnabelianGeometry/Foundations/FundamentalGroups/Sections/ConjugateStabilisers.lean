import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ConjugateStabilizersMarking

open B HR

theorem stab_conj {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (W W' : towerPlace k L A l S) (τ : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W'.1 ↔ τ.symm a ∈ W.1) : twStab W' = MulAut.conj τ • twStab W := by
  ext σ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv]
  show (∀ a, σ a ∈ W'.1 ↔ a ∈ W'.1) ↔ ∀ a, τ.symm (σ (τ a)) ∈ W.1 ↔ a ∈ W.1
  constructor
  · intro hσ a
    rw [← h, hσ, h, AlgEquiv.symm_apply_apply]
  · intro hσ a
    rw [h, h]
    have := hσ (τ.symm a)
    rwa [AlgEquiv.apply_symm_apply] at this

end ConjugateStabilizersMarking
end G
end PadicSections
