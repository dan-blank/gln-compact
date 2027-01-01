import GaussianModel.Foundations.Moduli.Regular.Tame
import GaussianModel.Foundations.Moduli.Tripod.SameLimit

noncomputable section
namespace GaussianFoundations.Moduli.Subcurve
open Lin.Sub Filter Topology Set Sheaf Places MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ρ : ℝ}

variable [Sheaves L] [Places L] {c c' : SmoothCurve L} {φ ψ : line → ℝ} {χ : ℝ → ℝ} {s : Stage}

structure Under (c' c : SmoothCurve L) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  alg : c'.Alg ≤ c.Alg
  sites : c'.σ.sites = c.σ.sites
  Γ {ι : Type} [Finite ι] (k) (F : L.Sheaf ι) : c'.σ.Γ k F = c.σ.Γ k F
  le {φ : line → ℝ} : IsProfile φ → ∀ k, c'.K k φ ≤ c.K k (ρ • φ)
  sup {φ ψ : line → ℝ} : IsProfile φ → IsProfile ψ → ρ • φ ≤ ψ → ∀ {k : ℕ}, (∫ σ, φ σ) + ∫ σ, ψ σ ≤ k → c'.K k φ ⊔ c.K k ψ = c.K k (ρ • φ)

abbrev scale (ρ : ℝ) (s : Stage) : Stage := ⟨s.χ, ρ * s.w, ρ * s.δ, s.n, s.h, s.k⟩

end GaussianFoundations.Moduli.Subcurve
