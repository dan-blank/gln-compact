import GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence
import GaussianModel.SteinbergRankThree.Adic.Douglas

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

theorem Bop.exists_mul_mul_eq {e e' : Bop K} {S : Set Site} (c : S.Countable) (o : e.On Sᶜ) (o' : e'.On Sᶜ) (i : e * e = e) (l : ‖e‖ ≤ 1)
    (l' : ‖e'‖ ≤ 1) (r : e.rank = e'.rank) : ∃ u v : Bop K, u.On Sᶜ ∧ v.On Sᶜ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ u * e * v = e' := by
  have small : e'.lattice ≤ ball 0 := norm_le_one_iff.1 l'
  obtain ⟨a, -, m⟩ := exists_act_lat (A := e.val.range) (M := e'.lattice) (bot_unique ((core.mono small).trans (by simp))) (by simpa [lattice])
  obtain ⟨p, p₀, p₁, p₂⟩ := exists_proj_act (ball 0) e.val.range
  have k : (a * p).act (ball 0) = e'.lattice := (act_comp ..).trans (by rw [p₂, ← m, lat, inf_comm])
  have int {f : K.Map Unit Unit} (d : Divisible 0 f) : ∃ u : Bop K, ‖u‖ ≤ 1 ∧ u.val = f := ⟨mk f ⟨0, d⟩, norm_le_one_iff.2 d, rfl⟩
  obtain ⟨u, nu, vu⟩ := int (k.trans_le small)
  obtain ⟨q, nq, vq⟩ := int (p₂.trans_le inf_le_left)
  have f : p * (e.val * p) = p := Lin.Map.ext fun x => by
    obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (p₀ x)
    rw [Lin.Map.mul_apply, Lin.Map.mul_apply, p₁ _ (by simp), ← h, ← Lin.Map.mul_apply, ← map_mul, i]
  obtain ⟨v, n, h⟩ := (lattice_le_iff (a := e') (b := u * e * q)).1 (by rw [← k, lattice, map_mul, map_mul, vu, vq, mul_assoc, mul_assoc, f])
  obtain ⟨g, fix, off⟩ := exists_perm_off c (fun b => cond b e e') (Bool.forall_bool.2 ⟨o', o⟩) fun b => cond b u (q * v)
  simp only [Bool.forall_bool, Bool.cond_false, Bool.cond_true] at fix off
  refine ⟨_, _, off.2, off.1, by rwa [norm_perm], by grw [norm_perm, norm_mul_le, nq, n, one_mul], ?_⟩
  simpa only [smul_mul', fix.1, fix.2, mul_assoc] using congrArg (g • ·) h.symm

end SteinbergRankThree

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Function Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {Y Y' Z Z' : Set H} {u v : Bop K} {τ : σ → P → ℝ≥0}

namespace Cuts
variable {L : Cuts K P H}

variable (L) in
structure Between (Y Y' : Set H) (u : Bop K) : Prop where
  off : L.Off u
  norm_le : ‖u‖ ≤ 1
  mul_cut : u * L.cut Y = u
  cut_mul : L.cut Y' * u = u
  measurable : MeasurableSet Y'

namespace Between

theorem of_off (m : MeasurableSet Y) (m' : MeasurableSet Y') (o : L.Off u) (l : ‖u‖ ≤ 1) : L.Between Y Y' (L.cut Y' * u * L.cut Y) :=
  ⟨((L.off_cut _).mul o).mul (L.off_cut _), by grw [norm_mul_le, norm_mul_le, L.norm_cut, L.norm_cut, l, one_mul, one_mul],
    by rw [mul_assoc, ← L.cut_inter m m, Set.inter_self], by rw [← mul_assoc, ← mul_assoc, ← L.cut_inter m' m', Set.inter_self], m'⟩

theorem mono (h : L.Between Y Y' u) (m : MeasurableSet Y) (m' : MeasurableSet Y') (n : MeasurableSet Z) (n' : MeasurableSet Z') (l : Y ⊆ Z)
    (l' : Y' ⊆ Z') : L.Between Z Z' u :=
  ⟨h.off, h.norm_le, by rw [← h.mul_cut, mul_assoc, ← L.cut_inter m n, Set.inter_eq_left.2 l],
    by rw [← h.cut_mul, ← mul_assoc, ← L.cut_inter n' m', Set.inter_eq_right.2 l'], n'⟩

protected theorem sum [Fintype ι] (m : MeasurableSet Y') {u : ι → Bop K} (h : ∀ k, L.Between Y Y' (u k)) : L.Between Y Y' (∑ k, u k) :=
  Finset.sum_induction _ _ (fun _ _ a b => ⟨a.off.add b.off, (IsUltrametricDist.norm_add_le_max ..).trans (max_le a.2 b.2),
    by rw [add_mul, a.3, b.3], by rw [mul_add, a.4, b.4], m⟩) ⟨.zero, by simp, by simp, by simp, m⟩ fun k _ => h k

theorem only_left (h : L.Between Y Y' u) (s) : L.only Y' (L.left u s) = L.left u s := by
  rw [only, ← Module.End.mul_apply, ← (L.off_cut _).left_mul h.off, h.cut_mul]

protected theorem le [OpensMeasurableSpace H] (h : L.Between Y Y' u) {s} (l : L.Le s fun i _ => τ i) : L.Le (L.left u s) fun i _ => τ i :=
  ⟨by rw [← h.only_left, only_only .univ h.measurable, Set.univ_inter], l.out.imp fun _ k => .of_fine fun R => .of_forall fun Z => by
    convert (k R .univ τ .univ (by simp)).left ((L.off_cut Z.set).mul h.off) (by grw [norm_mul_le, L.norm_cut, h.norm_le, one_mul]) with z
    rw [← only_apply .univ, l.only_univ, only_apply, h.off.left_apply, mul_assoc]⟩

end Between

variable (L) in
theorem exists_between (m : MeasurableSet Y) (m' : MeasurableSet Y') (e : volume.real (Y ∩ L.window) = volume.real (Y' ∩ L.window)) :
    ∃ u v, L.Between Y Y' u ∧ L.Between Y' Y v ∧ u * v = L.cut Y' := by
  have o (Z) : (L.cut Z).On (L.chart.sites : Set Site)ᶜ := On.compl (L.on_cut Z) L.disjoint.symm
  have i {Z} (m : MeasurableSet Z) : L.cut Z * L.cut Z = L.cut Z := by rw [← L.cut_inter m m, Set.inter_self]
  obtain ⟨u, v, a, b, c, d, h⟩ := Bop.exists_mul_mul_eq L.chart.sites.countable_toSet (o Y) (o Y') (i m) (L.norm_cut _) (L.norm_cut _)
    (tendsto_nhds_unique (L.rank_cut m) (e ▸ L.rank_cut m'))
  refine ⟨_, _, .of_off m m' (.of_on a disjoint_compl_left) c, .of_off m' m (.of_on b disjoint_compl_left) d, ?_⟩
  trans L.cut Y' * (u * (L.cut Y * L.cut Y) * v) * L.cut Y'
  · simp only [mul_assoc]
  · rw [i m, h, i m', i m']

end Cuts

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [X : IsLamination P Γ H] {j : Cocycle σ P Γ}

end SteinbergRankThree.Lam
