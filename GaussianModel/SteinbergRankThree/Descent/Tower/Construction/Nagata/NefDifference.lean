import GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.ConditionCount

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Surf

variable {K L : Ground} {q : ℕ}

namespace Origin₃
variable (O : Origin₃ K) (B : Ball) {ξ : K.S.SystemClass₂} {w : Fin q → ℝ} {t : ℝ}

@[simp] theorem degree_map (f : K.Hom L) : (O.map f).degree B = O.degree B := by
  simp only [degree, prod_map, Balls.cls_map f (O.fixed_prod _), dot_rulings_left, IsChange.cl_fst]

end Origin₃
end RankTwoForms
