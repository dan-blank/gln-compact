import GaussianModel.RankTwo.BaseChange.Main
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid

def _root_.RankTwoForms.Surf.SlopeBound {k : Lin} [Tensor k] [Complete k] (S : Surf k) (α : S.SystemClass₂) (A B : (Fun k).Sub Unit) (μ : ℝ) : Prop :=
  ∀ ⦃Y⦄, S.V.Subsheaf Y → A ≤ Y → Y ≤ B → dot α (S.chern A) - dot α (S.chern Y) ≤ μ * (rk Y - rk A)

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

def Safe (α : F.S.SystemClass₂) : Prop := ∀ ⦃A B : (Fun K.k).Sub Unit⦄ ⦃μ⦄, K.S.V.Subsheaf A → K.S.V.Subsheaf B → A ≤ B → K.S.SlopeBound (1, 0) A B μ →
  F.S.SlopeBound α (Fun.map e.emb A) (Fun.map e.emb B) μ

end SteinbergRankThree.Descent
