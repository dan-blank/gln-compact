import Mathlib
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Polynomial

theorem glue_vc_comp {G H : Type} [Group G] [Group H] (f : G →* H) (φ : H → ℂ) (h : IsVirtualCharacter₂ φ) :
    IsVirtualCharacter₂ (fun g => φ (f g)) := by
  obtain ⟨a, b, ρ₁, ρ₂, hφ⟩ := h
  exact ⟨a, b, ρ₁.comp f, ρ₂.comp f, fun g => hφ (f g)⟩

end GreenBrauerCharacters
end G
end PadicSections
