import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem apply_mem_fixedField_of_normal {S : Set (HPlace k L)} (N : Subgroup (towerGaloisGroup₂ k L A l S)) (hN : N.Normal)
    (ga : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) :
    y ∈ IntermediateField.fixedField N → ga y ∈ IntermediateField.fixedField N := by
  intro hy n
  have hm : ga⁻¹ * (n : towerGaloisGroup₂ k L A l S) * ga ∈ N := by
    have := hN.conj_mem _ n.2 ga⁻¹
    simpa using this
  have h1 := hy ⟨_, hm⟩
  change (ga⁻¹ * (n : towerGaloisGroup₂ k L A l S) * ga) y = y at h1
  change (n : towerGaloisGroup₂ k L A l S) (ga y) = ga y
  have h2 := congrArg ga h1
  simpa [AlgEquiv.mul_apply] using h2

end

end G
end PadicSections

end
