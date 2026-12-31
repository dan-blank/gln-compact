import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.ForestDimension
import GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.JetDimension
import GaussianModel.SteinbergRankThree.Lamination.Forests.Main
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.ShearedBoxJets
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.IndependentEdges

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I κ : Type} [Fintype A] [Fintype I]
  [DecidableEq I] {D : ThickGraphForest σ A κ} {w : A → ℝ} {E : Finset κ}

variable [TatePeriod] [DecidableEq A] [DecidableEq κ] {τ : Twist K} [τ.Sound] {Z : τ.Stage I}

namespace Twist.Stage.Row

variable (R : Z.Row A) (h : D.Wide w)

variable (E) in
abbrev tree : NefGradedModule (weights I) (UnitBallSubring₆ K) := (R.sum h {∅}).modulo (R.sum h (E.image ({·})))

variable {R h} {n : ℕ}

end SteinbergRankThree.Bundles.Twist.Stage.Row
