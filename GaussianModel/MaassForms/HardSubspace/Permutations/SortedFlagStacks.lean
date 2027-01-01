import GaussianModel.MaassForms.HardSubspace.Permutations.ProjectionsAndSigns
import GaussianModel.MaassForms.HardSubspace.Permutations.ProjectorControl

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Finset
variable {K Ω : Lin} [Tensor K] [Tensor Ω] {α β γ I : Type*} [Fintype α] {Q : Partition K α} {T : ℕ}

structure Stack (Q : Partition K α) (T : ℕ) where
  P : Partition K (Fin T)
  F : ℕ → K.Sub Unit
  uniform (t) : rk (P t) = (T : ℝ)⁻¹
  offQ : Q.In P.Off
  off (t) : P.Off (F t)
  anti (t) : F (t + 1) ≤ F t

namespace Stack
variable (s : Stack Q T)

def U : K.Sub Unit := s.P.mix (s.F ·)

def Lowers (A : Set α) : Prop := ∀ t, proj Q A ∈ into (s.F (t + 1)) (s.F t)

def image (e : SitedFieldEmbedding K Ω) : Stack (Q.image e.toEmb) T :=
  ⟨s.P.image e.toEmb, fun t => e (s.F t), by simp [s.uniform], fun a => Partition.off_emb (s.offQ a) e, fun t => Partition.off_emb (s.off t) e,
    fun t => e.mono (s.anti t)⟩

theorem dist_mix {F G : ℕ → K.Sub Unit} (f : ∀ t, s.P.Off (F t)) (g : ∀ t, s.P.Off (G t)) :
    dist (s.P.mix (F ·)) (s.P.mix (G ·)) = total T F G / T := by
  rw [s.P.dist_mix (f ·) (g ·), total, sum_range, sum_div]; simp only [s.uniform, inv_mul_eq_div]

theorem rk_mix {F : ℕ → K.Sub Unit} (f : ∀ t, s.P.Off (F t)) : rk (s.P.mix (F ·)) = (∑ t ∈ range T, rk (F t)) / T := by
  rw [s.P.rk_mix (f ·), sum_range, sum_div]; simp only [s.uniform, inv_mul_eq_div]

theorem spread [Fintype β] {f : α → β} (h : ∀ j, s.Lowers (f ⁻¹' {j})) {C : Class K} (q : Q.In C) (u : C s.U) :
    ∃ B B' : β → K.Sub Unit, (∀ j, C (B j) ∧ C (B' j) ∧ B j ≤ B' j ∧ B' j ≤ Q.map f j) ∧
      univ.sup B ≤ s.U ∧ s.U ≤ univ.sup B' ∧ ∑ j, (rk (B' j) - rk (B j)) ≤ 2 / T := by
  classical
  let G : ℕ → K.Sub Unit | 0 => ⊤ | t + 1 => s.F t
  have g : ∀ t, s.P.Off (G t) | 0 => Class.top _ | t + 1 => s.off t
  have r (B : β → K.Sub Unit) (l : ∀ j, B j ≤ Q.map f j) (J : Finset β) : ∑ j ∈ J, rk (B j) = rk (J.sup B) := by
    induction J using Finset.induction with
    | empty => simp [rk_bot]
    | insert j J n ih =>
      have := ((Q.map f).disjoint_sup (disjoint_singleton_left.2 n)).mono (sup_mono_fun fun j _ => l j) (sup_mono_fun fun j _ => l j)
      rw [sup_singleton] at this; rw [sum_insert n, ih, ← rk_sup_add_inf, this.eq_bot]; simp [rk_bot]
  have l j : img (proj Q (f ⁻¹' {j})) s.U ≤ Q.map f j := map_eq_span Q f j ▸ img_le_iff.2 fun _ _ => proj_apply_mem Q
  refine ⟨fun j => s.U ⊓ Q.map f j, fun j => img (proj Q (f ⁻¹' {j})) s.U,
    fun j => ⟨C.inf u (q.map f j), img_mem (proj_mem Q q) u, le_iff_elements_le.2 fun v m => mem_img.2 ⟨v, m.1, ?_⟩, l j⟩, by simp, ?_, ?_⟩
  · simpa [proj_eq_iff, ← map_eq_span] using! m.2
  · exact (le_sup_inf_span Q fun j => mem_into.2 (le_sup (f := fun j => img (proj Q (f ⁻¹' {j})) s.U) (mem_univ j))).trans
      (Finset.sup_le fun _ _ => inf_le_left)
  have lo : s.P.mix (fun t => s.F (t + 1)) ≤ univ.sup fun j => s.U ⊓ Q.map f j := by
    simp only [map_eq_span]; refine le_sup_inf_span Q fun j => ?_
    rw [mem_into, img_mix _ (proj_mem Q s.offQ) fun _ => s.off _]; exact s.P.mix_mono fun t => mem_into.1 (h j t)
  have hi : (univ.sup fun j => img (proj Q (f ⁻¹' {j})) s.U) ≤ s.P.mix (G ·) := Finset.sup_le fun j _ => by
    rw [U, img_mix _ (proj_mem Q s.offQ) fun _ => s.off _]
    exact s.P.mix_mono fun | ⟨0, _⟩ => le_top | ⟨t + 1, _⟩ => mem_into.1 (h j t)
  rw [sum_sub_distrib, r _ l, r _ fun _ => inf_le_right]; refine (sub_le_sub (rk_mono hi) (rk_mono lo)).trans ?_
  rw [s.rk_mix g, s.rk_mix fun t => s.off (t + 1), ← sub_div]; gcongr
  have a := sum_range_sub' (fun t => rk (G t)) T
  have b := sum_range_sub' (fun t => rk (s.F t)) T
  rw [sum_sub_distrib] at a b
  linarith [rk_le_one (G 0), rk_le_one (s.F 0), rk_nonneg (G T), rk_nonneg (s.F T)]

end Stack

theorem exists_sign (A : Set α) : ∃ s : α → ℤˣ, s ⁻¹' {-1} = A := by
  classical exact ⟨fun a => if a ∈ A then -1 else 1, by ext; simp⟩

end Maass.HardSubspace₂.Permutations
