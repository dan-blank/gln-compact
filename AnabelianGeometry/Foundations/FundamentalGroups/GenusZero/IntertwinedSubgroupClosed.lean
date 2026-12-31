import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SOut

variable {G : Type} [Group G] {E : Type} [Group E] [TopologicalSpace E] {E' : Type} [Group E']
  [TopologicalSpace E']

def cj (π : E →* G) (e : E) (x : π.ker) : π.ker :=
  ⟨e * (x : E) * e⁻¹, by
    have hx := x.2; rw [MonoidHom.mem_ker] at hx; simp [MonoidHom.mem_ker, hx]⟩

end Nf0SOut

end G
end PadicSections
