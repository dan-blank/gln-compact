import Mathlib
import AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.WordRepresentation

noncomputable section

namespace PadicSections
namespace G
namespace RestrictedMatrixDescent

open TruncatedWittModel WordOperatorAppend WordRepresentedFamily

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

section Fam

variable (M : Model W p Sg) (e k : ∀ κ, M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ)
  (hk : ∀ κ, e κ * k κ * e κ = k κ)

variable (b : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))

def phi (κ c : ℕ) (h : c ≤ κ) : PowerQuotientRing W p κ →+* PowerQuotientRing W p c :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p h))

end Fam

end RestrictedMatrixDescent
end G
end PadicSections
