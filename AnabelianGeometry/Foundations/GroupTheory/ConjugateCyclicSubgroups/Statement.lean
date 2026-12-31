import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Classical in
def inducedCharacterFromCyclic {Ga : Type} [Group Ga] (x : Ga) (ψ : Subgroup.zpowers x →* ℂˣ) (z : Ga) : ℂ :=
  ∑ᶠ g : Ga, if h : g * z * g⁻¹ ∈ Subgroup.zpowers x then ((ψ ⟨_, h⟩ : ℂˣ) : ℂ) else 0

end G
end PadicSections

end
