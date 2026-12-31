import Mathlib

namespace PadicSections
namespace G
namespace CyclicDoubleCosetCardinality

variable {Q : Type} [Group Q]

theorem mem_of_pow (C : Subgroup Q) (s γ : Q) (f : ℕ) (hfC : s * γ ^ f * s⁻¹ ∈ C) (t : ℕ) :
    s * γ ^ (f * t) * s⁻¹ ∈ C := by
  have : s * γ ^ (f * t) * s⁻¹ = (s * γ ^ f * s⁻¹) ^ t := by
    rw [pow_mul, ← conj_pow]
  rw [this]; exact C.pow_mem hfC t

end CyclicDoubleCosetCardinality
end G
end PadicSections
