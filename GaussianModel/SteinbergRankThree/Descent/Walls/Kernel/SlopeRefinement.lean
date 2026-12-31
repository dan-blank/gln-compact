import GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.WildSubsheafShadow

namespace SteinbergRankThree.Descent.Walls.Kernel
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms RankTwoForms.Surf Slopes Filter

variable {K F : RankTwoForms.Ground} (e : K.Hom F) (C : (Fun F.k).Sub Unit)

scoped notation "𝔥 " A:max => dot (1, 0) (Surf.chern (RankTwoForms.Ground.S _) A)

variable {e C} {A B D R N N' : (Fun K.k).Sub Unit} {μ t v w θ θ' d η : ℝ}

end SteinbergRankThree.Descent.Walls.Kernel
