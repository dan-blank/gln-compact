import GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.Height
import GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms RankTwoForms.Surf MeasureTheory Filter Topology Slopes

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {α : F.S.SystemClass₂} {Y : (Fun F.k).Sub Unit} {A : ℝ → (Fun K.k).Sub Unit}

namespace Slopes

theorem chern_map (e : K.Hom F) {B} (b : K.S.V.Subsheaf B) : F.S.chern (Fun.map e.emb B) = e.cl (K.S.chern B) := by
  simp only [← poles_eq_chern, e.change.cl_poles b]

end Slopes

end SteinbergRankThree.Descent
