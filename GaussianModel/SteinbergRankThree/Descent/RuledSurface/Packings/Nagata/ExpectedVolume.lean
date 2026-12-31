import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.VolumeIncrement
import GaussianModel.SteinbergRankThree.Surface.Extension

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Hodge.Fixed
variable {Ω : Lin} [Tensor Ω] {X Y Y' Z R : Sys Ω} {N A A' C : Ω.Sub Unit} {r w w' c δ ε θ : ℝ} {G : HaarGroup} {E : Profile G}

namespace Nagata

theorem inf_congr (l : C ≤ N) (e : N ⊓ A = N ⊓ A') : C ⊓ A = C ⊓ A' := by rw [← inf_eq_left.2 l, inf_assoc, e, inf_assoc]

theorem excess_congr_of_le (l : C ≤ N) (e : N ⊓ A = N ⊓ A') : exc C A = exc C A' := by
  simp only [exc]; linarith [rk_sup_add_inf C A, rk_sup_add_inf C A', congrArg rk (inf_congr l e)]

theorem cls_congr [Complete Ω] {V : Hodge.Variety Ω} (e : N ⊓ A = N ⊓ A') (x : V.Finite (sys N A)) (y : V.Finite (sys N A')) :
    V.cls (sys N A) = V.cls (sys N A') :=
  (cls_le_of_incl (Sys.incl_sys le_rfl (by simp [e]) (by simp)) x y).antisymm (cls_le_of_incl (Sys.incl_sys le_rfl (by simp [e]) (by simp)) y x)

theorem exists_of_incl {k : SubField Ω} (h : Sys.Incl k 0 X R) (x : k X.source) : ∃ (Q : Sys Ω) (N A A' : _), Q.Over k k ∧ sys N A = Q * X ∧
    (sys N A').IsSub k R ∧ (sys N A').rank = R.rank ∧ N ⊓ A = N ⊓ A' := by
  obtain ⟨Q, N, A, N', A', q, z, e, rfl, l, d, g⟩ := h
  have o : (sys Q ⊥).Over k k := by simpa [q] using (rk_nonneg Q).lt_of_ne' (by simpa)
  refine ⟨_, N, A, A', o, e.trans (mul_comm ..), Sys.isSub_sys ?_ l _, ?_, by simpa using d⟩
  · simpa [← e] using Sys.source_mem_mul x o.source
  · simp only [Sys.rank_sys]; rw [sup_comm] at g; linarith [Hulls.exc_sup_eq_sub_of_le l A', exc_nonneg N' (A' ⊔ N)]

end Nagata

namespace Surface.Var.Fresh
open Nagata
variable [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {z : P} (o : v.Fresh z) {ξ e p : v.variety.Cl}

structure Flag (E : Profile G) (δ : ℝ) (Z X : Sys Ω) : Prop where
  fixed : o.Fixed X
  rank : Z.rank = X.rank
  van : o.Van E δ Z X

def Reaches (E : Profile G) (ξ e : v.variety.Cl) (w : ℝ) : Prop := ∀ θ ∈ Set.Ico (0 : ℝ) 1, ∀ δ > 0, ∀ U, IsOpen U → (ξ, e) ∈ U →
  ∃ q ∈ U, ∃ m > (0 : ℝ), ∃ X Z Y Y', o.Flag ((θ * m) • E) δ Z X ∧ o.Flag ((θ * m) • E) δ Y' Y ∧ Y.IsSub o.old.const X ∧ Y.rank = X.rank ∧
    v.variety.cls X = m • q.1 ∧ v.variety.cls Y - v.variety.cls Y' = m • q.2 ∧ (w * m) ^ 2 ≤ v.variety.cls Z ⬝ v.variety.cls Z

variable {o}

namespace Flag
variable (h : o.Flag E δ Z X)
include h

theorem finite : v.variety.Finite Z := h.van.finite h.fixed h.rank

omit [v.Pointed] in
theorem mul_left (y : o.Fixed Y) : o.Flag E δ (Y * Z) (Y * X) :=
  ⟨y.mul h.fixed, by simp [h.rank], by simpa only [mul_comm Y] using h.van.mul_right h.fixed.old y.old⟩

omit [v.Pointed] in
theorem mono (l : δ ≤ ε) : o.Flag E ε Z X := { h with van := h.van.mono le_rfl l }

theorem incl (i : Sys.Incl o.old.const 0 X R) (r : o.Fixed R) : ∃ Y Y', o.Flag E δ Y' Y ∧ Y.IsSub o.old.const R ∧ Y.rank = R.rank ∧
    v.variety.cls Y = v.variety.cls X ∧ v.variety.cls Y' = v.variety.cls Z := by
  obtain ⟨Q, N, A, A', q, e, s, rk, k⟩ := exists_of_incl i h.fixed.old.source
  have c : Q.Over v.const v.const := q.mono o.le.const o.le.const
  have f := e ▸ h.mul_left (.const q)
  have y : o.Fixed (sys N A') := r.of_isSub s (rk ▸ r.over.pos)
  obtain ⟨C, N₁, A₁, B, z, x, hc, l, b, d, dies⟩ := f.van
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x.symm
  have k' : perm g N ⊓ perm g A = perm g N ⊓ perm g A' := by simpa using congrArg (perm g ·) k
  have f' : o.Flag E δ (sys C (perm g A')) (sys N A') :=
    ⟨y, by simpa only [← z, Sys.rank_sys, excess_congr_of_le l k', excess_congr_of_le le_rfl k] using f.rank, C, _, _, B, rfl, sys_perm .., hc, l, b,
      by simpa only [Sys.rank_sys, excess_congr_of_le b k', excess_congr_of_le le_rfl k] using d, dies⟩
  refine ⟨_, _, f', s, rk, ?_, ?_⟩
  · rw [← cls_congr k f.fixed.new y.new, e, cls_mul (.const c) h.fixed.new, cls_const c, zero_add]
  · rw [← cls_congr (inf_congr l k') (z ▸ f.finite) f'.finite, z, cls_mul (.const c) h.finite, cls_const c, zero_add]

end Flag

end Surface.Var.Fresh
end SteinbergRankThree
