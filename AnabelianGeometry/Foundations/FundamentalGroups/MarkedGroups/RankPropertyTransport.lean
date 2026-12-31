import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankProperty

namespace PadicSections
namespace G
namespace MarkedGroupRankTransport

open MarkedGroupRankProperty

variable {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [IsTopologicalGroup G] [IsTopologicalGroup G']

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
theorem cgLift_of (l : ℕ) (e : G ≃ₜ* G') (h : CgLift l G') : CgLift l G := by
  intro H hH χ c hc
  obtain ⟨ψ₁, hψ₁, hψ⟩ := h _ (open_map e H hH) (charEquiv l e H χ) c hc
  refine ⟨ψ₁.comp (e.toMulEquiv.subgroupMap H).toMonoidHom,
    ker_open_comp _ (cont_sub e H) _ hψ₁, fun x => ?_⟩
  have := hψ ((e.toMulEquiv.subgroupMap H) x)
  exact this.trans <| congrArg (fun u => Multiplicative.toAdd (χ.1 u))
    ((e.toMulEquiv.subgroupMap H).symm_apply_apply x)

end MarkedGroupRankTransport
end G
end PadicSections
