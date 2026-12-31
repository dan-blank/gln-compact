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
abbrev FrobeniusPsiRing.M (A : FrobeniusPsiRing) : Type := Matrix (Fin 2) (Fin 2) A.Γ
variable (A : FrobeniusPsiRing)
end PadicSections.G.OrderBoundAtPoint
