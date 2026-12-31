import GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.RegularTests
import GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.OrdinaryReductions
import GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Cells
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Embeddings

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {y : CMPoint}

variable (x) in
def contraction : x.pairs := shift x (slopeAt x.s) * (x.frobPair ^ 3)⁻¹

variable (x) in
def thickness (n : ℕ) : ℝ≥0 := ((x.p : ℝ≥0) ^ (3 * n))⁻¹

theorem Follows.act {Γ : Cell 𝓢.F} {A ε} (h : Follows 𝓢.V.const Γ A ε) (φ) : Follows 𝓢.V.const (Γ.map (𝓢.act φ)) (𝓢.act φ A) ε :=
  h.map (𝓢.carries φ).const fun m => ⟨(𝓢.carries φ⁻¹).const m, by rw [← 𝓢.act.mul_apply, inv_mul_cancel, 𝓢.act.one_apply]⟩

variable (𝓢) in
def Zeros (O : Set G) (A : 𝓢.F.Sub Unit) (δ : ℝ) : Prop := ∃ (a₀ : Letters 𝓢.F) (C : ℝ), a₀.Finite 𝓢.V ∧ ∀ V ∈ 𝓝 (1 : G), ∃ c > 0, ∀ᶠ n in atTop,
  ∀ Y ⊆ periodic x.s x.𝒟.emb O n, ∀ r, Many V r Y → ∃ t : Finset CMPoint, ↑t ⊆ Y ∧ c * r ≤ t.card ∧
    (∃ a b : Letters 𝓢.F, Degree 𝓢.v a C ∧ b.Finite 𝓢.V ∧ 𝓢.B.Isolated a b t fun y => thickness x n • (·.ord δ A ((𝓢.cm y).x A))) ∧
      ∃ a b : Letters 𝓢.F, Degree 𝓢.v a (thickness x n * C) ∧ b.Finite 𝓢.V ∧
        𝓢.B.Isolated (a₀ + a) b t fun y w => w.ord δ (𝓢.act (contraction x ^ n) A) ((𝓢.cm y).x (𝓢.act (contraction x ^ n) A))

end SteinbergRankThree.Gauss.Parabolic
