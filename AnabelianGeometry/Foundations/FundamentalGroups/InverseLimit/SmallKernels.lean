import Mathlib

namespace PadicSections
namespace G
namespace ProfiniteFiberLift

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem sep {H : ℕ → Type} [∀ N, Group (H N)] (pr : ∀ N, G →* H N)
    (hinf : (⨅ N, (pr N).ker) = ⊥) {x y : G} (h : ∀ N, pr N x = pr N y) : x = y := by
  have hm : x * y⁻¹ ∈ (⨅ N, (pr N).ker) := by
    rw [Subgroup.mem_iInf]
    intro N
    simp [MonoidHom.mem_ker, h N]
  rw [hinf, Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

end ProfiniteFiberLift
end G
end PadicSections
