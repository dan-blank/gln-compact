import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections
import GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology MeasureTheory

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B : (Fun k).Sub Unit}

theorem height_submodular (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) : height S (A ⊔ B) + height S (A ⊓ B) ≤ height S A + height S B := by
  simpa only [Surf.dot_add_right] using (Surf.Chern.submodular a b).dot (S.nef_rulings zero_le_one)

end

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {N : (Fun F.k).Sub Unit} {A Y Z : (Fun K.k).Sub Unit} {μ η s q δ : ℝ}

theorem subsheaf_map (a : K.S.V.Subsheaf A) : F.S.V.Subsheaf (Fun.map e.emb A) :=
  ⟨field_map e a.1, fun i => e.change.toChange_apply A ▸ (e.change.toChange.bdl i a.1).2 (a.2 i)⟩

theorem Gentle.map (h : Gentle K.S A μ) : Gentle F.S (Fun.map e.emb A) μ :=
  ⟨subsheaf_map e h.1, by simpa using safe_one e h.1 (Class.top _) le_top h.2⟩

end SteinbergRankThree.Descent.Pieces
