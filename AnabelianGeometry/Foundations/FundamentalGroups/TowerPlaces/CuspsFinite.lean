import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspFibres
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem ptCuspC_act_mul (x y : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ptCuspA_act (x * y) W = ptCuspA_act x (ptCuspA_act y W) := by
  apply Subtype.ext
  ext a
  rw [ptCuspA_mem_act, ptCuspA_mem_act, ptCuspA_mem_act, ← AlgEquiv.aut_inv, mul_inv_rev,
    AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.aut_inv]

theorem ptCuspC_res_comap (N : Subgroup (towerGaloisGroup₂ k L A l S)) (W : towerPlace k L A l S) :
    (ptCuspA_res N W).comap (algebraMap L (towerLayerField N)) = W.1.comap (algebraMap L (twT k L A l S)) := by
  ext x
  rfl

end G
end PadicSections

end
