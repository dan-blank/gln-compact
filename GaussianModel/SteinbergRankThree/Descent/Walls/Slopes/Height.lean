import GaussianModel.SteinbergRankThree.Descent.Walls.Defs
import GaussianModel.RankTwo.BaseChange.ClassCalculus.Main
import GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.TruncatedHeights
import GaussianModel.RankTwo.TameSystems.GaussianFlags.ClassIntegral
import GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Filter Topology MeasureTheory

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {A B N : (Fun k).Sub Unit} {α : S.SystemClass₂} {μ : ℝ}

theorem dot_one_chern (a : S.V.Subsheaf A) : dot (1, 0) (S.chern A) = ∑ i, ht ((S.V.height i).emb A) := by
  simp [← poles_eq_chern, poles_fst a, add_comm]

namespace Slopes

theorem nef_one : Nef ((1, 0) : S.SystemClass₂) := S.nef_rulings zero_le_one

@[simp] theorem chern_top : S.chern ⊤ = 0 := Chern.const S.V.const.top

@[simp] theorem chern_bot : S.chern ⊥ = 0 := Chern.const (Class.bot _)

theorem height_nonneg (A) : 0 ≤ dot (1, 0) (S.chern A) := nef_one.dot_nonneg (nef_chern A)

theorem submodular (n : Nef α) (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) :
    dot α (S.chern (A ⊔ B)) + dot α (S.chern (A ⊓ B)) ≤ dot α (S.chern A) + dot α (S.chern B) := by
  simpa using (Chern.submodular a b).dot n

theorem isClosed_height {φ : _ → ℝ} (c : Continuous φ) : IsClosed {A | S.V.Subsheaf A ∧ dot (1, 0) (S.chern A) ≤ φ A} :=
  isClosed_iff_frequently.2 fun A h => by
    have (v) (l : φ A < v) : S.V.Subsheaf A ∧ dot (1, 0) (S.chern A) ≤ v := by
      have := isClosed_dot_poles (ι := Unit) (nef_one (S := S)) (by simp) v
      simp only [poles_eq_chern] at this
      exact isClosed_iff_frequently.1 this A ((h.and_eventually ((c.tendsto A).eventually_le_const l)).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩)
    exact ⟨(this _ (lt_add_one _)).1, le_of_forall_gt_imp_ge_of_dense fun v l => (this v l).2⟩

variable (S) in
def degree : HarderNarasimhanLattice (fun A : (Fun k).Sub Unit => S.V.Subsheaf A) rk fun A => -dot (1, 0) (S.chern A) :=
  .ofRank (fun a b => ⟨Class.sup _ a b, Class.inf _ a b, by linarith [submodular nef_one a b]⟩) ⟨0, fun A _ => neg_nonpos.2 (height_nonneg A)⟩

instance : (degree S).IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ fun c => by simpa only [le_neg (a := c)] using isClosed_height (S := S) continuous_const

end Slopes
open Slopes

end SteinbergRankThree.Descent
