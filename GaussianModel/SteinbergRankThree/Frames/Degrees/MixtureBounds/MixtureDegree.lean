import GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.TwistedQuotients
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Hodge Hodge.Variety Finset Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {θ x ε : ℝ} {R T : Set Site} {N W K C X A Y : Ω.Sub Unit}
  {F : ℝ → Ω.Sub Unit} {Z : Sys Ω} {U : ℕ → Ω.Sub Unit}

theorem Twist.inf_kernel (t : Twist V T W K C) (l : W ⊓ K ≤ A) : W ⊓ (C ⊓ A ⊔ K) = W ⊓ A := by
  have := RankLattice.isModular (α := Ω.Sub Unit)
  conv_rhs => rw [← t.sup_eq, sup_comm, sup_inf_assoc_of_le _ l]
  rw [inf_comm W, sup_inf_assoc_of_le _ (inf_le_left.trans t.le), sup_comm, inf_comm]

theorem Twist.good (t : Twist V T W K C) (n : Nef ξ) (l : W ⊓ K ≤ A) (a : Tame V (sys W A))
    (d : ξ ⬝ V.chern (sys W A) ≤ exc W A * (ξ ⬝ V.cls (sys W K) + θ)) : Good V W K C (C ⊓ A) ∧ surplus ξ θ W K (C ⊓ A) ≤ 0 := by
  have f : V.field (C ⊓ A) := Class.inf _ (V.le t.const) (tame_sys.1 a).2.1
  have ⟨b, c⟩ := a.congr (Class.sup _ f t.field_K) (t.inf_kernel l)
  refine ⟨⟨inf_le_left, f, b⟩, sub_nonpos.2 ((n.dot_le c).trans ?_)⟩
  rwa [← excess_self_inf₃, t.inf_kernel l, excess_self_inf₃]

end SteinbergRankThree.Twisted
