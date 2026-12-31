import GaussianModel.SteinbergRankThree.Separation.Contacts.Defs
import GaussianModel.SteinbergRankThree.Frames.Model

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K L : Lin} [Tensor K] [Complete K] [Tensor L] [ValuedField L] {W : Weil Z} {σ : Action Z K}

def Weil.IsCentral (φ : W.pairs) : Prop := φ.1.2 ∈ central.range

namespace Model
variable (𝓜 : Model W σ)

structure Sound (t : Finset (𝓜.Fn.Sub Unit) × ℕ) (x y : 𝓜.Fn.Sub Unit → L.Sub Unit) : Prop where
  left : 𝓜.v.IsValue x
  right : 𝓜.v.IsValue y
  const (X) : x (𝓜.const X) = y (𝓜.const X)
  keeps (φ) : 𝓜.v.Keeps t fun X => x (𝓜.act φ X)

structure Tubes (B : 𝓜.Fn.Sub Unit) (a : ℝ) (O : Set G) : Prop where
  contracts {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : 𝓜.Fn.Sub Unit → L.Sub Unit), 𝓜.Sound t x y →
    ∀ φ, W.IsCentral φ → t.2 ≤ Z.exp φ.1.1 → exc (red (x B)) (red (y B)) ≤ δ → ∀ θ > 0, excMod θ (x B) (y B) ≤ a / 2 →
      excMod (2 * θ) (x (𝓜.act φ B)) (y (𝓜.act φ B)) ≤ ε
  bounded {δ : ℝ} : 0 < δ → ∃ n, ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x : 𝓜.Fn.Sub Unit → L.Sub Unit),
    ∃ c : Fin n → L.Res.Sub Unit, ∀ y, 𝓜.Sound t x y → exc (red (x B)) (red (y B)) < a / 2 → ∃ i, dist (c i) (red (y B)) ≤ δ
  isConj : ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : 𝓜.Fn.Sub Unit → L.Sub Unit), 𝓜.Sound t x y →
    ∀ φ, W.IsCentral φ → 1 ≤ Z.exp φ.1.1 → exc (red (x B)) (red (y B)) < a / 2 → ∀ γ ∈ O, ∀ γ' ∈ O,
      (∀ X ∈ 𝓜.v.regular, red (x (𝓜.act φ X)) = red (x (𝓜.v.act (G.toGt γ) X))) →
      (∀ X ∈ 𝓜.v.regular, red (y (𝓜.act φ X)) = red (y (𝓜.v.act (G.toGt γ') X))) → IsConj (G.realPart γ) (G.realPart γ')

end Model
end SteinbergRankThree
