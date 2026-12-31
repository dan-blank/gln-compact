import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Jets
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.BlockLinearAlgebra
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.IteratedImprovement

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Copies)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply onMap_diag hasMap_diag)
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Fintype α] {S T : Set Site}

theorem exists_le_rank (X : K.Sub ι) {r : ℝ} (p : 0 ≤ r) (l : r ≤ rk X) : ∃ E ≤ X, rk E = r :=
  let ⟨_, s, o⟩ := exists_on X
  let ⟨E, _, _, _, _, _, _, h⟩ := Hall.exists_larger (G := ⊥) IsRich.out trivial trivial bot_le (by simpa) l s s (Class.bot _) o; ⟨E, h⟩

theorem sum_act_le {u : α → K.Map ι κ} {M N} (h : ∀ j, (u j).act M ≤ N) : (∑ j, u j).act M ≤ N :=
  Finset.sum_induction u (·.act M ≤ N) (fun _ _ a b => (act_add_le ..).trans (sup_le a b)) (by simp) fun j _ => h j

theorem on_sum {u : α → K.Map ι κ} (h : ∀ j, On T (u j).graph) : On T (∑ j, u j).graph :=
  Finset.sum_induction u (On T ·.graph) (fun _ _ a b => by sites) (by sites) fun j _ => h j

theorem exists_map_of_rel (R : K.Sub (κ ⊕ μ)) (e : K.Map ι κ) (h : R.comap .inr = ⊥) (l : e.range ≤ R.map .fst) :
    ∃ f : K.Map ι μ, (∀ x, R.Rel (e x) (f x)) ∧ ∀ M, f.act M = (sub R).relImage (e.act M) := by
  have a : (R.relComp e.graph).map .fst = ⊤ := top_unique fun x _ => by
    exact mem_map_fst.2 (by simpa using mem_map_fst.1 (l (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)))
  have b : (R.relComp e.graph).comap .inr = ⊥ := by rw [← relImage_bot] at h ⊢; rw [← h]; ext; simp
  refine ⟨.ofGraph _ a b, fun x => ?_, fun M => ?_⟩
  · simpa using show (R.relComp e.graph).Rel x (Lin.Map.ofGraph _ a b x) from (Lin.Map.graph_ofGraph _ a b).le (Lin.Map.rel_graph.2 rfl)
  · rw [act_eq_relImage, act_eq_relImage, Lin.Map.graph_ofGraph, Hom.map_relComp, relImage_relComp]

structure Retract (e : K.Map ι ι) (f : K.Map κ κ) (u : K.Map ι κ) (d : K.Map κ ι) : Prop where
  up_le : u.act (ball 0) ≤ ball 0
  down_le : d.act (ball 0) ≤ ball 0
  down_up : d.comp u = e
  left_up : f.comp u = u
  up_right : u.comp e = u
  left_down : e.comp d = d
  down_right : d.comp f = d

theorem exists_retract {e : K.Map ι ι} {f : K.Map κ κ} (i : e.comp e = e) (j : f.comp f = f) (a : e.act (ball 0) ≤ ball 0)
    (b : f.act (ball 0) ≤ ball 0) (r : rk e.range ≤ rk f.range) : ∃ u d, Retract e f u d := by
  obtain ⟨E, l, k⟩ := exists_le_rank f.range (rk_nonneg e.range) r
  obtain ⟨β⟩ := nonempty_basis (M := lat E) (E := e.range) (by simp [k])
  obtain ⟨p, -, p₂, p₃⟩ := exists_proj_act (ball 0) E
  have iso : GraphIso β.rel ⊥ e.range ⊥ E := by simpa using β.iso
  obtain ⟨u, u₁, u₂⟩ := exists_map_of_rel β.rel e iso.slack β.source.ge
  obtain ⟨d, d₁, d₂⟩ := exists_map_of_rel β.rel.relSymm p iso.symm.slack (le_trans (by simpa using congr(span $p₃).le) iso.symm.source.ge)
  have m (x) : u x ∈ E := iso.target.le (mem_map_snd.2 ⟨_, u₁ x⟩)
  have F (x) : f (u x) = u x := by obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (l (m x)); rw [← h]; exact congr($j y)
  have I (x) : e (e x) = e x := congr($i x)
  have D (x) : d (u x) = e x := sub_eq_zero.1 <| mem_bot.1 <| β.kernel.le <| by
    have := d₁ (u x)
    rw [p₂ _ (m x), rel_relSymm] at this
    rw [← relPreimage_bot]; simpa using this.sub (u₁ x)
  refine ⟨u.comp e, e.comp (d.comp f), ?_, ?_, by ext1; simp [F, D, I], by ext1; simp [F], by ext1; simp [I], by ext1; simp [I], by
    simp only [Lin.Map.comp_assoc, j]⟩
  · grw [act_comp, a, u₂, a, β.image, lat_le_ball]
  · grw [act_comp, act_comp, b, d₂, p₃, inf_comm, Hom.map_relSymm, relImage_relSymm]
    exact (act_mono _ (β.down_self.trans_le (lat_le_ball _))).trans a

theorem Retract.perm {e : K.Map ι ι} {f : K.Map κ κ} {u d} (h : Retract e f u d) (g) :
    Retract ((perm g).onMap e) ((perm g).onMap f) ((perm g).onMap u) ((perm g).onMap d) :=
  ⟨by simpa [move_act] using (move g).mono h.1, by simpa [move_act] using (move g).mono h.2, by simpa using congr((GaussianFoundations.perm g).onMap $(h.3)),
    by simpa using congr((GaussianFoundations.perm g).onMap $(h.4)), by simpa using congr((GaussianFoundations.perm g).onMap $(h.5)),
    by simpa using congr((GaussianFoundations.perm g).onMap $(h.6)), by simpa using congr((GaussianFoundations.perm g).onMap $(h.7))⟩

abbrev rep (ι : Type) [Finite ι] : Bop K →+* K.Map ι ι := (diag ι).comp Bop.val

theorem rep_comp (x y : Bop K) : (rep ι x).comp (rep ι y) = rep ι (x * y) := by rw [map_mul]; rfl
theorem perm_rep (g : Equiv.Perm Site) (x : Bop K) : (perm g).onMap (rep ι x) = rep ι (g • x) := by simp

theorem rep_act (x : Bop K) (M : K.Mod Unit) : (rep ι x).act (M.pow ι) = ((Bop.val x).act M).pow ι := by
  ext y
  simp only [mem_act, mem_pow, RingHom.comp_apply, onMap_diag, diag_apply]
  refine ⟨fun ⟨u, m, e⟩ i => ⟨_, m i, e ▸ rfl⟩, fun h => ?_⟩
  choose u m e using h
  exact ⟨(u · ()), m, funext fun i => congr($(e i) ())⟩

theorem rep_ball (x : Bop K) : (rep ι x).act (ball 0) = x.lattice.pow ι := by rw [← ball_pow, rep_act]; rfl

theorem rk_rep (x : Bop K) : rk (rep ι x).range = Nat.card ι * x.rank := by simpa [Bop.lattice, Bop.rank] using congr(rk (span $(rep_ball (ι := ι) x)))

variable [SteinbergRankThree.Datum]

theorem exists_retract_on {e f : Bop K} (p : IsProj e) (q : IsProj f) (c : S.Countable) (t : (T \ S).Infinite) (l : S ⊆ T) (x : e.On S) (y : f.On S)
    (r : Nat.card ι * e.rank ≤ Nat.card κ * f.rank) : ∃ u d, Retract (rep ι e) (rep κ f) u d ∧ On T u.graph ∧ On T d.graph := by
  obtain ⟨u, d, h⟩ := exists_retract (e := rep ι e) (f := rep κ f) (by rw [rep_comp, p.2])
    (by rw [rep_comp, q.2]) (diag_act_le p.1) (diag_act_le q.1) (by rwa [rk_rep, rk_rep])
  obtain ⟨R, n, a, b⟩ := Site.exists_large ((eventually_on u.graph).and (eventually_on d.graph))
  obtain ⟨g, f, s⟩ := exists_perm_into c n t
  replace s := s.trans (Set.union_subset (Set.inter_subset_right.trans l) le_rfl)
  refine ⟨(perm g).onMap u, (perm g).onMap d, ?_, by simpa using On.mono (On.image a g) s, by simpa using On.mono (On.image b g) s⟩
  simpa only [perm_rep, x.fixed f, y.fixed f] using h.perm g

theorem exists_blocks_fin (t : T.Infinite) {N : ℕ} {m : Fin N → ℝ} (p : ∀ j, 0 ≤ m j) (s : ∑ j, m j = 1) :
    ∃ π : Fin N → Bop K, Blocks T π ∧ ∑ j, π j = 1 ∧ ∀ j, (π j).rank = m j := by
  have h {e : Bop K} (q : IsProj e) (r : e.rank = ∑ j, m j) : ∃ π : Fin N → Bop K, Bop.Orth π ∧ ∑ j, π j = e ∧ ∀ j, (π j).rank = m j := by
    clear s
    induction N generalizing e with
    | zero => exact ⟨![], ⟨nofun, nofun⟩, by simpa using (Bop.rank_eq_zero.1 (by simpa using r)).symm, nofun⟩
    | succ N h =>
      rw [Fin.sum_univ_succ] at r
      have l : m 0 ≤ e.rank := r ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => p _)
      obtain ⟨S, s, o⟩ := e.exists_on
      obtain ⟨c, o', x, t⟩ := Bop.exists_proj_rank (K := K) s (div_nonneg (p 0) e.rank_nonneg) (div_le_one_of_le₀ l e.rank_nonneg)
      have k := o.commute o' disjoint_compl_right
      have k' := (Commute.one_right _).sub_right k
      have a : e.rank * c.rank = m 0 := t ▸ mul_div_cancel_of_imp' fun z => (z ▸ l).antisymm (p 0)
      obtain ⟨π, O, s, R⟩ := h (fun j => p j.succ) (q.mul x.compl k') <| by
        rw [o.rank_mul (Bop.On.one.sub o') disjoint_compl_right, Bop.rank_one_sub x.idem]; linarith
      have u (j) : e * c * π j = 0 := by
        rw [← show (∑ i, π i) * π j = π j by simpa using O.sum_mul j 1, s, ← mul_assoc, k.symm.mul_mul_mul_comm, mul_one_sub, x.idem]; simp
      have v (j) : π j * (e * c) = 0 := by
        rw [← show π j * ∑ i, π i = π j by simpa using O.mul_sum j 1, s, mul_assoc, k'.symm.mul_mul_mul_comm, one_sub_mul, x.idem]; simp
      exact ⟨Fin.cons (e * c) π, ⟨Fin.cases (q.mul x k) O.proj, by simpa [Pairwise, Fin.forall_fin_succ, u, v] using O.mul⟩,
        by simp [s, ← mul_add], Fin.cases ((o.rank_mul o' disjoint_compl_right).trans a) R⟩
  obtain ⟨π, o, e, r⟩ := h .one (by simp [s])
  choose R c x using fun j => (π j).exists_on
  obtain ⟨g, -, l⟩ := exists_perm_into Set.countable_empty (Set.countable_iUnion c) (T := T) (by simpa)
  exact ⟨_, ⟨o.perm g, fun j => (((x j).mono (Set.subset_iUnion R j)).perm g).mono (by simpa only [Set.inter_empty, Set.empty_union] using l)⟩,
    by simp [← Finset.smul_sum, e], by simpa⟩

theorem exists_blocks (t : T.Infinite) {m : α → ℝ} (p : ∀ j, 0 ≤ m j) (s : ∑ j, m j = 1) :
    ∃ π : α → Bop K, Blocks T π ∧ ∑ j, π j = 1 ∧ ∀ j, (π j).rank = m j :=
  let e := Fintype.equivFin α
  let ⟨π, o, s, r⟩ := exists_blocks_fin (K := K) t (fun j => p (e.symm j)) ((e.symm.sum_comp m).trans s)
  ⟨π ∘ e, ⟨⟨fun _ => o.proj _, o.mul.comp_of_injective e.injective⟩, fun _ => o.on _⟩, (e.sum_comp π).trans s, by simp [r]⟩

theorem exists_retract_blocks {e π : α → Bop K} (p : Blocks S e) (q : Blocks S π) (c : S.Countable) (t : (T \ S).Infinite) (l : S ⊆ T)
    (r : ∀ j, Nat.card ι * (e j).rank ≤ Nat.card κ * (π j).rank) : ∃ u d, Retract (rep ι (∑ j, e j)) 1 u d ∧ On T u.graph ∧ On T d.graph ∧
      ∀ j, (rep κ (π j)).comp u = u.comp (rep ι (e j)) := by
  classical
  choose u d h x y using fun j => exists_retract_on (p.proj j) (q.proj j) c t l (p.on j) (q.on j) (r j)
  have z {β : Type} [Finite β] {π : α → Bop K} (q : Blocks S π) {i j} (n : i ≠ j) (x) : rep β (π i) (rep β (π j) x) = 0 := by
    rw [← Lin.Map.mul_apply, ← map_mul, q.mul n]; simp
  have a₁ (j x) : rep κ (π j) (u j x) = u j x := congr($((h j).left_up) x)
  have a₂ (j x) : u j (rep ι (e j) x) = u j x := congr($((h j).up_right) x)
  have a₃ (j x) : rep ι (e j) (d j x) = d j x := congr($((h j).left_down) x)
  have a₄ (j x) : d j (rep κ (π j) x) = d j x := congr($((h j).down_right) x)
  have b₁ (i j x) : rep κ (π i) (u j x) = if i = j then u j x else 0 := by split; exacts [‹i = j› ▸ a₁ .., by rw [← a₁ j, z q ‹_›]]
  have b₂ (i j x) : u i (rep ι (e j) x) = if i = j then u j x else 0 := by split; exacts [‹i = j› ▸ a₂ .., by rw [← a₂ i, z p ‹_›, map_zero]]
  have b₃ (i j x) : rep ι (e i) (d j x) = if i = j then d j x else 0 := by split; exacts [‹i = j› ▸ a₃ .., by rw [← a₃ j, z p ‹_›]]
  have b₄ (i j x) : d i (u j x) = if i = j then rep ι (e j) x else 0 := by
    split; exacts [‹i = j› ▸ congr($((h i).down_up) x), by rw [← a₄, b₁, ite_eq_right ‹_›, map_zero]]
  refine ⟨∑ j, u j, ∑ j, d j, ⟨sum_act_le fun j => (h j).1, sum_act_le fun j => (h j).2, ?_, rfl, ?_, ?_, rfl⟩, on_sum x, on_sum y, fun j => ?_⟩ <;>
    ext1 <;> simp [-RingHom.coe_comp, b₁, b₂, b₃, b₄]

end SteinbergForms.Filling.Limit
