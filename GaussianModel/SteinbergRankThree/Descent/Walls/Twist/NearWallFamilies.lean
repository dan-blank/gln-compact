import GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections
import GaussianModel.RankTwo.Descent.Classes.Order

noncomputable section
namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Pieces Filter Topology

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {μ ν ε : ℝ}

variable (e) in
def Near (μ η : ℝ) (X : Sys (Fun F.k)) : Prop := ∃ N A B, Gentle K.S B μ ∧ dist (N ⊓ Fun.map e.emb B) (N ⊓ A) ≤ η ∧ sys N A = X

variable {X : ℕ → Sys (Fun F.k)} {f : ℕ → ℝ}

end SteinbergRankThree.Descent.Walls.Twist
