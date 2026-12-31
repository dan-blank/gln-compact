import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open Classical Pointwise

structure FrobeniusTraceFormulaData (R A : Type) [CommRing R] [CommRing A] [Algebra R A] where
  Q : ℕ
  y : Aˣ
  φ : A →ₐ[R] A
  ψ : A →ₗ[R] A
  k : ℕ → ℕ
  e : ∀ d, Fin (k d) → A

end TowerRegulators
end G
end PadicSections
