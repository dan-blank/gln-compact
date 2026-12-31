import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.TreeTopForm
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Kunneth
import GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.Main
import GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Numbers.WideSheafNumbers

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Curves Function Finset Matrix
open scoped FinsetFamily

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I J κ : Type} [Fintype A] [DecidableEq A] [Fintype I]
  [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] {D : ThickGraphForest σ A κ} {w : A → ℝ} {τ : Twist K} [τ.Sound] {Z : τ.Stage I}
  {Z' : τ.Stage J}

variable (D) in
def ThickGraphForest.corank (L : Label K (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) : ℝ := realModuleDim₂ (D.ideals L w {∅}) - realModuleDim₂ (D.ideals L w (univ.image ({·})))

variable (D) in
def ThickGraphForest.Quadratic (L : Label K (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) (l : ℝ) (a : A → ℝ) : Prop :=
  ∃ c, ∀ v ≥ w, D.corank L v = l * ((∑ b, v b) ^ 2 + ∑ b, a b * v b + c)

namespace Twist.Stage.Row

variable (R : Z.Row A) (f : RealForm) (ε : I → ℤˣ) (h : D.Wide w)

def value (𝔉 : Finset (Finset κ)) : ℝ := (R.sum h 𝔉).rank (f.state K ε univ.toList)

def euler : ℝ := R.value f ε h {∅} - R.value f ε h (univ.image ({·}))

@[simp] theorem value_empty : R.value f ε h ∅ = 0 := R.rank_empty ..

variable {n : ℕ} {Z : τ.Stage (Fin (n + 1))} (R : Z.Row A)

@[reducible] def tail : (Z.part (Fin.succEmb n)).Row A := R.part _ (.refl A) (R.active ·.succ)

variable {l : ℝ} {a : A → ℝ}

end SteinbergRankThree.Bundles.Twist.Stage.Row
