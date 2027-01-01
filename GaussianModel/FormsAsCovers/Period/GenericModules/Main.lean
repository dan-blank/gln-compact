import GaussianModel.FormsAsCovers.Period.GenericModules.Mean
import GaussianModel.FormsAsCovers.Period.GenericModules.Curve

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}
variable {τ : Ω.Sub Unit → Ω.Sub Unit → ℝ}

namespace Box
theorem eq_integral (c : Continuous f) (a : B.IsAdditive τ) (k : B.IsContinuous τ) (d : B.HasDensity τ f) (h : B.IsMod P' P) :
    τ P' P = ∫ σ, f σ ∂B.length P' P := a.unique (isAdditive_mean c) k (isContinuous_mean c) d hasDensity_mean h

theorem near (c : Continuous f) (a : B.IsAdditive τ) (k : B.IsContinuous τ) (d : B.HasDensity τ f) (h : B.IsMod P' P) (p : IsProfile φ)
    (le : φ ≤ B.ψ) (kills : B.K φ ≤ P') {r : ℝ} (n : ∀ σ, φ σ ≠ 0 → |f σ - r| ≤ ε) : |τ P' P - r * B.len P' P| ≤ ε * B.len P' P :=
  eq_integral c a k d h ▸ h.integral_near Rules.IsOpenProfile.zero.profile p B.profile.1 le kills (by simp) c fun σ e => n σ e.symm

end Box

end FormsAsCovers.Period.Pieces
