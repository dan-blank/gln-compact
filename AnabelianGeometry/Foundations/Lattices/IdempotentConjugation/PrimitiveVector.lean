import Mathlib
import AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.CompatibleMatrices

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveUnitTarget

open TruncatedWittModel WordOperatorAppend WordRepresentedFamily RestrictedMatrixDescent Matrix

variable {W : Type} [CommRing W] {p : W} {Sg : Type}
variable (M : Model W p Sg) (e k : ∀ κ, M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ)
  (hk : ∀ κ, e κ * k κ * e κ = k κ) (he : ∀ κ, e κ * e κ = e κ)
  (b : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))

theorem prim_unit (κ : ℕ) (bb : Module.Basis (Fin 2) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))
    (hdiv : ∀ a : PowerQuotientRing W p κ, IsUnit a ∨
      ∃ t, a = (Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : PowerQuotientRing W p κ) * t)
    (x : M.L κ) (hx : e κ x = x)
    (hprim : ¬ ∃ y : M.L κ, x = (Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : PowerQuotientRing W p κ) • y) :
    IsUnit (bb.repr ⟨x, x, hx⟩ 0) ∨ IsUnit (bb.repr ⟨x, x, hx⟩ 1) := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨t0, ht0⟩ := (hdiv _).resolve_left h0
  obtain ⟨t1, ht1⟩ := (hdiv _).resolve_left h1
  apply hprim
  refine ⟨((t0 • bb 0 + t1 • bb 1 : LinearMap.range (e κ)) : M.L κ), ?_⟩
  have hs := bb.sum_repr ⟨x, x, hx⟩
  rw [Fin.sum_univ_two, ht0, ht1] at hs
  have := congrArg (fun z : LinearMap.range (e κ) => (z : M.L κ)) hs
  simp only at this
  rw [← this]
  simp [mul_smul, smul_add]

end PrimitiveUnitTarget
end G
end PadicSections
