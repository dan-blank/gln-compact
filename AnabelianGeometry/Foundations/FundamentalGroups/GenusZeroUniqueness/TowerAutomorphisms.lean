import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioDeckLifts

open B CrossRatioConstants

variable {k' : Type} [Field k'] {l n : ℕ}

theorem symm_t {a : Fin n → Option k'} (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (hf : HR.FixesLineCoordinate l a gh) :
    gh.symm (HR.tM l a) = HR.tM l a := by
  rw [RingEquiv.symm_apply_eq]; exact hf.symm

theorem symm_c {a : Fin n → Option k'} (gs : k' ≃+* k') (gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a)
    (hc : ∀ c, gh (HR.cM l a c) = HR.cM l a (gs c)) (c : k') :
    gh.symm (HR.cM l a c) = HR.cM l a (gs.symm c) := by
  rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]

end CrossRatioDeckLifts
end G
end PadicSections
