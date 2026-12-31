import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.SaturatedQuotient
import GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.ToriFactor
import GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter Finset

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I κ : Type} [Fintype A] [Fintype I]
  [DecidableEq A] [DecidableEq I] {D : ThickGraphForest σ A κ} {w : A → ℝ} {τ : Twist K} [τ.Sound] {Z : τ.Stage I}

private instance {P : Type} [Leaf P] (J : Jets K P) : Nonsingular K J.Fun := .of_forms J.jetAt fun _ h => Jets.Fun.ext h

variable (D) in
def ThickGraphForest.ideals (L : Label K (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) (𝔉 : Finset (Finset κ)) : L.Sub :=
  𝔉.sup fun F => L.T (.pi fun a => canonical (w a)) (piWeight (fun a => metric (w a)) * D.mono F)

namespace Twist.Stage.Row

variable (R : Z.Row A)

end SteinbergRankThree.Bundles.Twist.Stage.Row
