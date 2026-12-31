import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.WideForest
import GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Main

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset Filter
open scoped FinsetFamily

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι]

variable [TatePeriod] (W : Framing K) (f : RealForm) {τ : Twist K} [τ.Sound] (deg : τ.HasDegree)

@[reducible] def bundleTestTree : TestTree K :=
  have := W.pos
  have : 0 < logCostWidthConstant := by simp [logCostWidthConstant]
  ⟨curveTestSystem W f deg, W, le_rfl, Curve.space_self, W.w / (2 * logCostWidthConstant), 2 * logCostWidthConstant * (1 + W.w / (2 * logCostWidthConstant)), by positivity, by positivity⟩

namespace TestTree.Star.Tree

variable {W f deg} [Fintype κ] {X : (bundleTestTree W f deg).Star ι} (T : X.Tree κ) (s : κ → ℤˣ)

def curveEquiv : κ ≃ T.curves s := .ofBijective (fun j => ⟨(bundleTestTree W f deg).curve (T.copy j) (s j), by simp [curves]⟩)
  ⟨fun _ _ e => by_contra fun n => let ⟨x, m⟩ := W.sites_nonempty
    (T.apart n).ne_of_mem ⟨x, m, rfl⟩ ⟨x, m, rfl⟩ congr($e.1.emb ⟨x, m⟩), fun ⟨_, m⟩ => .imp (fun _ => Subtype.ext) (by simpa [curves] using m)⟩

@[simp] theorem sign_curveEquiv (j) : (T.curveEquiv s j).1.sign = s j := rfl

variable [DecidableEq ι] [DecidableEq κ]

end TestTree.Star.Tree

end SteinbergRankThree.Picard.Wild
