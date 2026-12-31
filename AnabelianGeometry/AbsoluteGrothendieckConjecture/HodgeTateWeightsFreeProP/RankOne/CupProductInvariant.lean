import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

section

variable {Γ K : Type*} [Group Γ] [Field K]

structure cupProductPrimitiveData (ψ φ a κ : Γ → K) : Prop where
  hψ : ∀ g h, ψ (g * h) = ψ g * ψ h
  hψ0 : ∀ g, ψ g ≠ 0
  hφ : ∀ g h, φ (g * h) = φ g + ψ g * φ h
  ha : ∀ g h, a (g * h) = a g * ψ h + a h
  hκ : ∀ g h, κ (g * h) = κ g + κ h + a g * φ h

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
