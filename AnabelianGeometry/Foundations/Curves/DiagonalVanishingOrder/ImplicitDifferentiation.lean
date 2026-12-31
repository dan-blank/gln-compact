import Mathlib
import AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaVarieties.SpecializationComposition Finset

namespace ImplicitDifferentiationAtPlace

variable {Ω : Type} [Field Ω]

theorem to_nat (s : Sp Ω) (n : ℕ) : s.SpecializesTo₂ (n : Ω) (n : Ω) := by
  refine ⟨natCast_mem s.w n, ?_⟩
  have e : (⟨(n : Ω), natCast_mem s.w n⟩ : s.w) = (n : s.w) := by ext; simp
  rw [e, map_natCast]

theorem to_one (s : Sp Ω) : s.SpecializesTo₂ 1 1 := by simpa using to_nat s 1

def P (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → Ω) (x y : Ω) : Ω := ∑ n ∈ S, c n * x ^ n.1 * y ^ n.2
end ImplicitDifferentiationAtPlace

end PadicSections.G
