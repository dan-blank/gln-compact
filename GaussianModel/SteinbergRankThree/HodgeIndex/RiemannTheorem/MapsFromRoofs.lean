import GaussianModel.SteinbergRankThree.HodgeIndex.ClassSpace
import GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A B K M Y : Ω.Sub Unit} {X : Sys Ω} {s t δ ε : ℝ}

namespace Riemann

theorem dist_inf_le (Y A B : Ω.Sub Unit) : dist (Y ⊓ A) (Y ⊓ B) ≤ dist A B := by simpa using dist_inf_inf Y A Y B

theorem dist_inf_mono (l : Y ≤ N) : dist (Y ⊓ A) (Y ⊓ B) ≤ dist (N ⊓ A) (N ⊓ B) := by
  simpa only [← inf_assoc, inf_eq_left.2 l] using dist_inf_le Y (N ⊓ A) (N ⊓ B)

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_shrink (p : 0 < s) (l : s ≤ exc N A) : ∃ Q, k Q ∧ Q ≠ ⊥ ∧ exc (N ⊓ Q) A = s ∧ sys (N ⊓ Q) A = sys N A * sys Q ⊥ := by
  have z := p.trans_le l
  obtain ⟨Q, q, -, e, -⟩ := r.exists_general (N := (⊤ : Ω.Sub Unit)) (Y := Empty.elim) (t := s / exc N A) nofun (Class.top _) (by positivity)
    (by simpa [div_le_one z])
  obtain ⟨S, c, n, a⟩ := Sys.exists_sites N A
  obtain ⟨g, i⟩ := exists_on_compl c Q
  have rank : exc (N ⊓ perm g Q) A = s := by simp [excess_inf_eq_mul_rk₂ n a i, e, mul_div_cancel₀ _ z.ne']
  exact ⟨_, k.perm_mem g q, fun z => p.ne (by simpa [z, exc] using rank), rank, by rw [sys_mul n a i (Class.bot _), sup_bot_eq]⟩

theorem exists_place (h : Sys.Incl k δ X (sys N A)) (p : 0 < (1 - 2 * δ) * exc N A) : ∃ Q M B, k Q ∧ Q ≠ ⊥ ∧ sys M B = X * sys Q ⊥ ∧ M ≤ N ∧
    exc M B = (1 - 2 * δ) * exc N A ∧ dist (M ⊓ B) (M ⊓ A) ≤ δ * exc N A := by
  obtain ⟨Q, M, B, q, z, e, l, d, g⟩ := Sys.incl_sys_iff.1 h
  rw [sup_comm, exc_sup_eq_sub_of_le l] at g
  obtain ⟨Q', q', z', rank, e'⟩ := exists_shrink (N := M) (A := B) r p (by
    linarith [le_of_abs_le (abs_rk_sub_le (M ⊓ B) (M ⊓ A)), excess_eq_rank_sub_rank_inf₂ M A, excess_eq_rank_sub_rank_inf₂ M B])
  obtain ⟨P, c, o, m⟩ := Sys.exists_const_mul q z q' z'
  exact ⟨P, _, B, c, o, by rw [e', e, mul_assoc, m], inf_le_left.trans l, rank, (dist_inf_mono inf_le_left).trans d⟩

end Riemann

end SteinbergRankThree.Hodge
