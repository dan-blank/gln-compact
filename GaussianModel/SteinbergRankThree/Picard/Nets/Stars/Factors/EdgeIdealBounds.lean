import GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import GaussianModel.SteinbergRankThree.Lamination.Forests.ContinuousProfiles
import GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Topology Finset
open scoped NNReal

theorem exists_prod_pow_le {J κ : Type} [Fintype J] [Fintype κ] [DecidableEq κ] (col : J → κ) {x : J → ℝ≥0} {p : κ → ℝ} {m n : J → ℕ}
    (one : ∀ j, x j ≤ 1) (o : ∀ k, 0 ≤ p k) (e : ∑ k, p k = 1) (l : ∀ j, m j ≤ n j * p (col j)) : ∃ k, ∏ j : {j // col j = k}, x j ^ n j ≤ ∏ j, x j ^ m j := by
  obtain ⟨k, -, h⟩ := exists_min_image univ (fun k => ∏ j : {j // col j = k}, x j ^ n j) (nonempty_of_sum_ne_zero (e.trans_ne one_ne_zero))
  have this (y : ℝ≥0) : y = ∏ k, y ^ p k := NNReal.eq (by simp [← Real.rpow_sum_of_nonneg y.coe_nonneg fun k _ => o k, e])
  refine ⟨k, (this _).trans_le ((prod_le_prod fun k a => ?_).trans (Fintype.prod_fiberwise col _).le)⟩
  grw [NNReal.rpow_le_rpow (h k a) (o k), ← NNReal.finsetProd_rpow]
  refine prod_le_prod fun ⟨j, e⟩ _ => ?_
  rw [← NNReal.rpow_natCast_mul, ← NNReal.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (x j).2 (one j) (Nat.cast_nonneg _) (e ▸ l j)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι J J' κ : Type} [Fintype J] [Fintype J'] [Fintype κ]

namespace Edge

variable (e : Edge ι) {g : ι → G} {z : ι → Hs}

protected abbrev gap := graphGap e.a e.b e.U

theorem gap_eq {δ} (m : shift (g e.a) (g e.b) δ ∈ e.U) (n : gap (unitMat δ • z e.a) (z e.b) ≠ 1) : e.gap g z = gap (unitMat δ • z e.a) (z e.b) :=
  (finprod_mem_inter_mulSupport ..).symm.trans ((finprod_mem_congr ((e.sparse.subsingleton ..).eq_singleton_of_mem ⟨m, n⟩) fun _ _ => rfl).trans finprod_mem_singleton)

theorem gap_le {δ} (m : shift (g e.a) (g e.b) δ ∈ e.U) : e.gap g z ≤ gap (unitMat δ • z e.a) (z e.b) :=
  (eq_or_ne ..).elim (fun h => (graphGap_le_one ..).trans h.ge) fun n => (e.gap_eq m n).le

def weight (e : J → Edge ι) (t : J → ℝ) (i : σ) (g : ι → G) (z : ι → Hs) : ℝ≥0 := ∏ j, (e j).gap g z ^ expo (t j) i

protected abbrev D (T : DisjointFramings K ι) (α : Profile 𝔾) : K.Sub Unit := (T e.a).frame.D (T e.b).frame α

variable [Fintype ι]

theorem isWeight_weight (e : J → Edge ι) (t) : IsWeight (weight (σ := σ) e t) :=
  .prod fun j _ => (isWeight_graphGap _ _ (e j).measurable (e j).bounded).power (.expo _)

variable [DecidableEq ι] (T : DisjointFramings K ι)

theorem isNef : IsNef fun (_ : σ) g z => (∏ a, canon (z a)) ^ graphCostWidth * e.gap g z := by
  convert (Ideals.isNef_prod_canon {e.a, e.b}ᶜ graphCostWidth).mul (isNef_graphGap (σ := σ) e.a e.b e.measurable e.bounded e.sparse) using 4
  rw [← prod_compl_mul_prod {e.a, e.b}, prod_pair e.ne, mul_pow, mul_assoc]

theorem ideal_le_D {ρ} (w : IsWeight ρ) {t} (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ e.gap g z ^ expo t i) {α : Profile 𝔾}
    (h : ∀ u, 0 < α u → u ∈ e.U ∧ α u ≤ t) : T.source.sub (T.ideal ρ) ≤ e.D T α := by
  refine (T.source.sub_mono fun s a => Cuts.mem_graphKer.2 fun δ u Z m k => ?_).trans ((T.sub_graphKer_le_D e.ne α).trans inf_le_right)
  have v : IsWeight T.metric := .pi fun _ => (isMetric_metric _).1
  obtain ⟨-, c, a⟩ := (Label.mem_T (v.mul w)).1 a
  refine (Cuts.only_app Z (isOper_graph ..) s).trans
    (Cuts.Vanishes.along_eq_zero ⟨_, (IsMetric.size c).1.mul v, a.only m fun _ => ?_⟩ (isGraph_smul e.ne ⊥ _))
  filter_upwards [l, eventually_imp_distrib_left.2 (scaledExponent_mono (s := u) (t := t))] with i l x g o z _
  grw [l, mul_assoc]; gcongr _ * (_ * ?_)
  obtain p | p := le_or_gt u 0
  · rw [exponent_eq_zero_of_nonpos p, pow_zero]; exact pow_le_one' (graphGap_le_one ..) _
  obtain ⟨a, b⟩ := h _ (p.trans_le (k g o.1))
  exact (pow_le_pow_left' (e.gap_le a) _).trans (pow_le_pow_right_of_le_one' (gap_le_one ..) (x ((k g o.1).trans b)))

variable (e : J → Edge ι) {α : J → Profile 𝔾} {s t : J → ℝ}

structure IsFan : Prop where
  injective : Injective fun j => (e j).b
  ne (j k) : (e j).b ≠ (e k).a

variable (α s) in
structure Above : Prop where
  sparse (j) : Sparse graphSpread (support (α j))
  le (j) : ∀ u ∈ (e j).U, s j ≤ α j u
  wide (a) : graphCostWidth * ∑ j, (α j).peak < (T a).w

variable {T e}

theorem Above.le_ideal_of_isFan (h : Above T e α s) (f : IsFan e) (l : ∀ j, t j < s j) :
    T.source.space ⊓ ⨅ j, (e j).D T (α j) ≤ T.source.sub (T.ideal (weight e t)) := by
  classical
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty J
  · exact inf_le_left.trans (Ideals.sec_one.ge.trans (Ideals.ideal_mono (by simp [weight])))
  have : Nonempty ι := ⟨(e j).a⟩
  obtain ⟨z⟩ := Leaf.nonempty (P := Hs)
  obtain ⟨ε, p, l⟩ := (eventually_all.2 fun j => eventually_lt_nhds (half_pos (sub_pos.2 (l j)))).exists_gt
  let b j := (e j).b
  have inj : Injective b := f.injective
  have all {q : ι → Prop} (x : ∀ j, q (b j)) (y : ∀ v, (¬∃ j, b j = v) → q v) (v) : q v := by grind
  let F : Forest ι := ⟨extend b (.inl <| Edge.a <| e ·) fun _ => .inr (1, z), extend b 1 0, fun {u v} => by
    induction v using all with
    | x j => simp only [inj.extend_apply]; rintro ⟨⟩; simp [b, f.ne]
    | y v n => simp [extend_apply' _ _ _ n]⟩
  let ψ := extend b α 0
  have fit : F.Fits T fun (_ : Unit) v => ψ v := by
    refine ⟨fun v => (ψ v).peak, fun v => ⟨F.cost_forest_order_bound_of_sparse (ψ v).continuous.measurable (ψ v).hasCompactSupport ?_ (ψ v).peak_nonneg (ψ v).le_peak
      (fun _ _ => le_rfl) v, (h.wide v).trans_le' ?_⟩⟩
    · induction v using all with
      | x j => simpa only [ψ, inj.extend_apply] using h.sparse j
      | y v n => simp [ψ, extend_apply' _ _ _ n, Sparse]
    rw [Fintype.sum_of_injective b inj _ (fun v => (ψ v).peak) (fun v n => by simp [ψ, extend_apply' _ _ _ n]) (by simp [ψ, inj.extend_apply]),
      Forest.load, ← add_sum_erase _ _ (mem_univ v)]
    gcongr; exacts [fun v _ _ => (ψ v).peak_nonneg, fun u m => by simpa using ne_of_apply_ne _ (F.depth_lt (by simpa using m)).ne']
  obtain ⟨ρ, w, k⟩ := (fit.lower ε).exists_within (fun _ => (Divisor.continuous _).measurable) p
  refine le_trans (le_iInf (all (fun j => ?_) fun v n => ?_))
    ((F.iInf_edge_le T p ψ).trans ((T.source.sub_sections_inf _).ge.trans ((T.source.sub_mono k).trans (Ideals.ideal_mono ?_))))
  · simp only [Forest.edge, F, ψ, inj.extend_apply]; exact inf_le_inf_left _ (iInf_le _ j)
  · simp only [Forest.edge, F, ψ, extend_apply' _ _ _ n, Sum.elim_inr, Pi.zero_apply, Frame.K_zero]
    exact inf_le_left.trans (le_inf le_rfl (T.space_eq.le.trans (iInf_le _ v)))
  filter_upwards [eventually_all.2 fun S : Set J => w.2 (extend b (S.indicator t) 0)] with i w g z
  choose! δ m n using fun j (n : (e j).gap g z ≠ 1) => exists_ne_one_of_finprod_mem_ne_one n
  refine (w {j | (e j).gap g z ≠ 1} g z (extend b δ 1) (all (fun j => ?_) fun v n => by simp [extend_apply' _ _ _ n])).trans
    (Fintype.prod_of_injective b inj _ _ (fun v n => by simp [extend_apply' _ _ _ n]) fun j => ?_).ge <;>
    simp only [Forest.addr, Forest.dist, Forest.base, F, ψ, inj.extend_apply, Sum.elim_inl] <;> by_cases o : (e j).gap g z = 1
  · simp [o]
  · rw [Set.indicator_of_mem (by exact o)]
    exact fun _ => le_sub_iff_add_le.2 (le_max_of_le_left (by have := h.le j _ (m j o); rw [max_eq_left p.le]; linarith [l j]))
  · simp [o]
  · rw [Set.indicator_of_mem (by exact o), (e j).gap_eq (m j o) (n j o)]

theorem _root_.SteinbergRankThree.Lam.DisjointFramings.iInf_ideal_le (T : DisjointFramings K ι) {ρ : κ → _} (w : ∀ k, IsWeight (ρ k)) {n r} (c : Ideals.IsNefAfterTwistsCost σ n r) {t u : ℝ} (o : 0 ≤ t)
    (l : t < u) (wide : ∀ a, n * u ≤ (T a).w) (le : ∀ᶠ i in σ.𝒰, ∀ g z, ∃ k, ρ k i g z ≤ r g z ^ expo u i) :
    T.label.sections T.cocycle ⊓ ⨅ k, T.ideal (ρ k) ≤ T.ideal fun i g z => r g z ^ expo t i := by
  rintro s ⟨m, h⟩
  have μ : IsMetric T.metric := .pi fun _ => isMetric_metric _
  have this {ρ} (w : IsWeight ρ) (h : s ∈ T.ideal ρ) : ∀ᶠ C : ℤ in atTop, T.label.Le s fun i g z => size C i * T.metric i g z * ρ i g z :=
    let ⟨_, t, h⟩ := (Label.mem_T (μ.1.mul w)).1 h
    (tendsto_intCast_atTop_atTop.eventually_ge_atTop t).mono fun _ l => h.trans fun i g z => by dsimp only; grw [mul_assoc, l]
  obtain ⟨C, a, b⟩ := ((this (.const 1) (by simpa [DisjointFramings.ideal, Label.T_eq_sections μ Ideals.keeps_metric])).and
    (eventually_all.2 fun k => this (w k) ((Submodule.mem_iInf _).1 h k))).exists
  refine ⟨m, Cuts.mem_span_le.2 ⟨C, ?_⟩⟩
  simp only [← mul_assoc]
  refine Forests.le_of_approx c.isNef (Ideals.isNef_prod_canon _ n) c.le ((IsNef.size C).mul (.pi fun a => isNef_metric ((T a).w - n * u))) ?_ o l fun η p => ?_
  · filter_upwards [eventually_exponent_nat_mul n u, eventually_all.2 fun a => eventually_exponent_eq_add_sub (mul_nonneg n.cast_nonneg (o.trans l.le)) (wide a)] with i e f g z
    simp only [DisjointFramings.metric, piWeight, metric, f, e, pow_add, prod_mul_distrib, prod_pow, pow_mul]; ring
  have M := (IsMetric.size C).mul μ
  have this (S : Finset κ) : ∃ ν, IsMetric ν ∧ (∀ k ∈ S, ∀ i g z, ν i g z ≤ ρ k i g z ⊔ η ^ expo u i) ∧
      T.label.Le s fun i g z => size C i * T.metric i g z * ν i g z := by
    induction S using cons_induction with
    | empty => exact ⟨_, .const one_pos, by simp, a⟩
    | cons k S _ ih =>
      obtain ⟨ν, m, l, a⟩ := ih
      have n := ((IsMetric.const p).power (.expo u)).sup_left (w k)
      exact ⟨_, n.inf m, (forall_mem_cons ..).2 ⟨fun _ _ _ => inf_le_left, fun k o i g z => inf_le_of_right_le (l k o i g z)⟩,
        (Cuts.Le.inf ((b k).trans fun _ _ _ => mul_le_mul_right le_sup_left _) a (M.mul n).1 (M.mul m)).trans fun _ _ _ => (mul_min ..).ge⟩
  obtain ⟨ν, -, l, a⟩ := this univ
  refine a.mono fun _ => le.mono fun i h g _ z _ => ?_
  obtain ⟨k, h⟩ := h g z
  grw [l k (mem_univ k), h, (pow_left_mono _).map_max]

end Edge

end SteinbergRankThree.Picard
