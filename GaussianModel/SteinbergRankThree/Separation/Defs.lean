import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements
import GaussianModel.SteinbergRankThree.Frames.Model

namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Separation
open scoped Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ)

def Separated : Prop := ∃ V ∈ 𝓝 (1 : 𝔾), ∀ ψ : Profile 𝔾, ψ ≠ 0 → tsupport ψ ⊆ V → ∃ w, ∀ T ∈ 𝓜.S.frames, w ≤ T.width →
  ∀ O ∈ 𝓝ˢ ((tsupport ψ)⁻¹ * tsupport ψ), ∃ t : Finset (K.Sub Unit), ∃ ε > 0, ∀ᶠ p : ℕ in atTop,
    ∀ [Fact p.Prime] (P : Val K) {H} (𝒟 : W.Local p H) (s : Split ℚ_[p]) (v), s.IsAt v → s.Integral →
      (∀ X ∈ t, ∀ Y ∈ t, rk (X ⊔ Y) ≤ rk (P.red X ⊔ P.red Y) + ε) → (∀ z ∈ H, ∀ X : K.Sub Unit, P.red (σ z X) = P.red X) →
      ∀ (y y' : CMPoint) (X X'), y.Ordinary 𝒟.emb s → y'.Ordinary 𝒟.emb s → 𝓜.const X = T.K (𝓜.cm y) ψ → 𝓜.const X' = T.K (𝓜.cm y') ψ →
        exc (P.red X) (P.red X') < T.unit * ψ.area / 2 → ∃ g ∈ O, g • y = y'

end SteinbergRankThree.Model
