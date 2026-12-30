import ZilberPink.UniversalFamilyEffective.Words
import ZilberPink.SiegelEffective.UniformBounds.ConeIdealTree

set_option autoImplicit false
noncomputable section
namespace UniversalFamilyEffective.A
open SiegelZilberPink MvPolynomial SiegelEffective SiegelEffective.U.ConeIdealTreeStatement

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
omit [Fintype κ] in
theorem DegF.mono {w ω ω' : ℕ} {W : Set A} (h : DegF θ w ω W) (l : ω ≤ ω') : DegF θ w ω' W := fun c =>
  let ⟨P, a, ⟨⟨k, b, d⟩, e⟩, f⟩ := h c; ⟨P, a, ⟨⟨k, b.trans l, d⟩, e⟩, f⟩
end UniversalFamilyEffective.A
