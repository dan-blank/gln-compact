import GaussianModel.Foundations.Moduli.Defs

namespace GaussianFoundations.Moduli
open Filter Set Sheaf Places MeasureTheory

structure SmoothCurve.IsAtom {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (Λ t : ℝ) (J : L.Place → ℝ) : Prop where
  regular : c.Regular J
  crossing {β β'} : c.Tame β → c.Tame β' → (∀ ξ ∈ tsupport β, β ξ + Real.exp (t - ξ) < β' (ξ - t)) →
    ∀ᶠ k in atTop, lenMod J (sheaf (c.kernel k β) ⊔ sheaf (c.kernel k β')) ≤ lenMod J (sheaf (c.kernel k β))
  apart {β β'} {k : ℕ} : c.Tame β → c.Tame β' → (∀ ξ ∈ tsupport β, ∀ ξ' ∈ tsupport β', ξ' - ξ ∈ Ioo 0 Λ) → (∫ ξ, β ξ) + ∫ ξ, β' ξ < k →
    ∀ᵐ v, J v ≠ 0 → val v (c.kernel k β) ⊔ val v (c.kernel k β') = ⊤

end GaussianFoundations.Moduli
