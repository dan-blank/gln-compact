import Mathlib

namespace PadicSections.G.OrderBoundAtPoint

open Matrix

structure FrobeniusPsiRing where
  Γ : Type
  [cr : CommRing Γ]
  (p Q : ℕ)
  (π y : Γ)
  φ : Γ →+* Γ
  ψ : Γ →+ Γ
attribute [instance] FrobeniusPsiRing.cr
variable (A : FrobeniusPsiRing)
end PadicSections.G.OrderBoundAtPoint
