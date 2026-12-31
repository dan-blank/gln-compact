import GaussianModel.SteinbergRankThree.Adic.OperatorNorm
import GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {α β : Type} [Finite α] [Finite β] {S : Set Site} {I J : K.Mod Unit} {M Y Z : K.Mod α}
  {a : K.Map α β} {e : K.Map α α}

theorem act_smul (i : Lies S I) (o : On Sᶜ a.graph) (m : Lies Sᶜ M) : a.act (I • M) = I • a.act M := by
  have : a.image ((span I).pow α) ≤ (span I).pow β := Lin.Map.image_le_iff.2 fun x m => by
    obtain ⟨z, n, rfl⟩ := (map_inf_pow (show Indep a.graph (span I) by sites) .fst).ge (x := x) (by simpa using m)
    simpa [Lin.Map.mem_graph.1 n.1] using fun b => mem_pow.1 n.2 (.inr b)
  rw [act_eq_relImage a M, smul_relImage, ← act_eq_relImage, left_eq_inf]
  rw [← sub_le_sub_iff_le, ← act_sub] at this
  grw [smul_le_span_pow]; simpa using this

theorem act_pow (i : Lies S I) (o : On Sᶜ a.graph) : a.act (I.pow α) = I • a.act (ball 0) := by simpa using act_smul i o (lies_ball _ 0)

end SteinbergRankThree
