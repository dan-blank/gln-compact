import GaussianModel.RankTwo.Planes.Polynomials.Operators

noncomputable section
namespace RankTwoForms.Planes.Acts
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] modByMonic divByMonic
variable {τ : Scale} {α κ κ' : Type} [Finite κ] [Finite κ'] {R : (τ → Qbar) → Prop} {f g m m' : τ → Qbar[X]} {Q : Width τ} {r t v ε θ : ℝ} {a b c c' : Qbar}
  {T : τ → Qbar[X] → Qbar[X]} {L : Lin} (𝒜 : Acts Q R L) {x : κ → L.M} {Y : L.Sub Unit} [PolyClosed R] [Q.Linear]

theorem mem_bot_pow : x ∈ (⊥ : L.Sub Unit).pow κ ↔ x = 0 := by simp [funext_iff]

theorem oper_rem (h : IsOper R T) (q : IsMonic R Q m t) (x) : 𝒜.oper κ κ' T (𝒜.rem κ m x) = 𝒜.oper κ κ' (fun i p => T i (p %ₘ m i)) x :=
  𝒜.oper_oper h q.rem (fun _ _ => degree_modByMonic_le_left) x

theorem oper_quo (h : IsOper R T) (q : IsMonic R Q m t) (x) : 𝒜.oper κ κ' T (𝒜.quo κ m x) = 𝒜.oper κ κ' (fun i p => T i (p /ₘ m i)) x :=
  𝒜.oper_oper h q.quo (fun _ _ => degree_divByMonic_le ..) x

theorem oper_jet (h : IsOper R T) (p : Powers R c) (ε x) :
    𝒜.oper κ κ' T (𝒜.jet κ c ε x) = 𝒜.oper κ κ' (fun i p => T i (taylor c p %ₘ X ^ Q.len ε i)) x :=
  𝒜.oper_oper h (.jet p _) (fun _ _ => degree_modByMonic_le_left.trans (by simp)) x

theorem degree_affine_le (a c : Qbar) (p : Qbar[X]) : (p.comp (C a * X + C c)).degree ≤ p.degree := by
  obtain rfl | z := eq_or_ne p 0
  · simp
  exact degree_eq_natDegree z ▸ degree_le_of_natDegree_le (natDegree_comp_le.trans (mul_le_of_le_one_right' natDegree_linear_le))

theorem oper_affine (h : IsOper R T) (p : Powers R a) (q : Powers R c) (x) :
    𝒜.oper κ κ' T (𝒜.affine κ a c x) = 𝒜.oper κ κ' (fun i p => T i (p.comp (C a * X + C c))) x := 𝒜.oper_oper h (.affine p q) (fun _ => degree_affine_le a c) x

theorem affine_affine (p : Powers R a) (q : Powers R c) (p' : Powers R b) (q' : Powers R c') (x) :
    𝒜.affine κ a c (𝒜.affine κ b c' x) = 𝒜.affine κ (b * a) (b * c + c') x := by
  rw [affine, 𝒜.oper_affine (.affine p q) p' q', affine]; simp [comp_assoc, _root_.mul_add, mul_assoc, add_assoc]

theorem rem_rem (q : IsMonic R Q m t) (q' : IsMonic R Q m' r) (d : ∀ᶠ i in τ.𝒰, m i ∣ m' i) (x) : 𝒜.rem κ m (𝒜.rem κ m' x) = 𝒜.rem κ m x :=
  (𝒜.oper_rem q.rem q' x).trans (DFunLike.congr_fun (x := x) (𝒜.oper_congr (q.rem.comp q'.rem)
    (d.mono fun i d _ => modByMonic_eq_of_dvd_sub (q.1 i) (d.trans (dvd_modByMonic_sub ..)))))

theorem jet_eq (p : Powers R c) (ε x) : 𝒜.jet κ c ε x = 𝒜.cut κ ε (𝒜.affine κ 1 c x) := by
  rw [cut_eq, rem, 𝒜.oper_affine (.cut _) .one p]; simp [jet, taylor_apply]

theorem jet_mem_polys (p : Powers R c) (ε x) : 𝒜.jet κ c ε x ∈ 𝒜.polys κ ε := Lin.Map.mem_image.2 ⟨_, trivial, (𝒜.jet_eq p ε x).symm⟩

theorem cut_jet (p : Powers R c) (l : θ ≤ ε) (x) : 𝒜.cut κ θ (𝒜.jet κ c ε x) = 𝒜.jet κ c θ x := by rw [𝒜.jet_eq p, 𝒜.jet_eq p, cut_cut, min_eq_left l]

theorem jet_mem (p : Powers R c) (ε) (s : 𝒜.Stable Y) (h : x ∈ Y.pow κ) : 𝒜.jet κ c ε x ∈ Y.pow κ := 𝒜.oper_mem (.jet p _) s h

theorem jet_eq_rem (p : Powers R c) (z : 0 ≤ ε) (x) : 𝒜.jet κ c ε x = 𝒜.affine κ 1 c (𝒜.rem κ (Q.root c ε) x) := by
  rw [affine, 𝒜.oper_rem (.affine .one p) (.root p z), jet]; simp only [(taylor_div_mod ..).2, C_1, one_mul]; rfl

variable [Ranked L]

@[simp] theorem affine_one : 𝒜.affine κ 1 0 = 1 := by simp [affine]

theorem affine_mem_polys (p : Powers R a) (q : Powers R c) (z : 0 ≤ v) (h : x ∈ 𝒜.polys κ v) : 𝒜.affine κ a c x ∈ 𝒜.polys κ v :=
  𝒜.oper_mem_of_le (.affine p q) (fun _ => degree_affine_le a c) z h

theorem rem_eq_jet (p : Powers R c) (z : 0 ≤ ε) (x) : 𝒜.rem κ (Q.root c ε) x = 𝒜.affine κ 1 (-c) (𝒜.jet κ c ε x) := by
  simp [𝒜.jet_eq_rem p z, 𝒜.affine_affine .one p.neg .one p]

theorem jet_mem_iff (p : Powers R c) (z : 0 ≤ ε) (s : 𝒜.Stable Y) : 𝒜.jet κ c ε x ∈ Y.pow κ ↔ 𝒜.rem κ (Q.root c ε) x ∈ Y.pow κ :=
  ⟨fun h => by rw [𝒜.rem_eq_jet p z]; exact 𝒜.oper_mem (.affine .one p.neg) s h, fun h => by rw [𝒜.jet_eq_rem p z]; exact 𝒜.oper_mem (.affine .one p) s h⟩

theorem kernel_eq (p : Powers R c) (z : 0 ≤ ε) : 𝒜.kernel κ v c ε = 𝒜.multiples κ v (Q.root c ε) := by
  ext x; simp only [kernel, multiples, Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot, ← mem_bot_pow, 𝒜.jet_mem_iff p z (Class.bot _)]

section
variable (q : IsMonic R Q m t)
include q

theorem rem_mem_polys (x) : 𝒜.rem κ m x ∈ 𝒜.polys κ t :=
  𝒜.oper_mem_polys q.rem ((𝒜.polys_eq_top le_rfl).ge trivial) (Q.ratio_len (Nat.cast_nonneg _)) q.ratio
    (.of_forall fun i p _ => (degree_modByMonic_lt p (q.1 i)).trans_le degree_le_natDegree)

theorem rem_of_mem (h : x ∈ 𝒜.polys κ t) : 𝒜.rem κ m x = x :=
  (𝒜.oper_congr_on q.rem .id h q.ratio (.of_forall fun i _ d => (modByMonic_eq_self_iff (q.1 i)).2 (degree_eq_natDegree (q.1 i).ne_zero ▸ d))).trans (by simp)

theorem rem_add_quo (x) : 𝒜.rem κ m x + 𝒜.mul κ m (𝒜.quo κ m x) = x := by
  rw [mul, 𝒜.oper_quo (.mul q.poly) q, rem, ← Lin.Map.add_apply, ← 𝒜.oper_add q.rem ((IsOper.mul q.poly).comp q.quo)]; simp [modByMonic_add_div]

theorem quo_mem_polys (z : 0 ≤ v) (h : x ∈ 𝒜.polys κ (v + t)) : 𝒜.quo κ m x ∈ 𝒜.polys κ v :=
  𝒜.oper_mem_polys q.quo h (Q.ratio_add (Q.ratio_len z) q.ratio) (Q.ratio_len z) (.of_forall fun i p d => by
    by_cases l : p.degree < (m i).degree
    · rw [(divByMonic_eq_zero_iff (q.1 i)).2 l]; exact WithBot.bot_lt_coe _
    rw [← degree_add_divByMonic (q.1 i) (not_lt.1 l), degree_eq_natDegree (q.1 i).ne_zero, add_comm, Nat.cast_add] at d
    exact lt_of_add_lt_add_right d)

theorem rem_mul_of_dvd (p : IsPoly R f) (d : Q.DegLe f r) (e : ∀ᶠ i in τ.𝒰, m i ∣ f i) (h : x ∈ 𝒜.polys κ v) (z : 0 ≤ v) (l : v + r ≤ Nat.card κ) :
    𝒜.rem κ m (𝒜.mul κ f x) = 0 := by
  rw [rem, 𝒜.oper_mul q.rem p d h z l, 𝒜.oper_congr (q.rem.comp (.mul p)) (e.mono fun i e p => (modByMonic_eq_zero_iff_dvd (q.1 i)).2 (e.mul_right p))]; simp

theorem multiples_eq (l : t ≤ v) (l' : v ≤ Nat.card κ) : 𝒜.multiples κ v m = (𝒜.mul κ m).image (𝒜.polys κ (v - t)) := by
  have z := sub_nonneg.2 l
  ext x; simp only [multiples, Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot, Lin.Map.mem_image]
  refine ⟨fun h => ⟨_, 𝒜.quo_mem_polys q z (x := x) (by simpa using h.1), by simpa [h.2] using 𝒜.rem_add_quo q x⟩, ?_⟩
  rintro ⟨y, h, rfl⟩
  exact ⟨by simpa using 𝒜.mul_mem_polys q.poly q.degLe h z, 𝒜.rem_mul_of_dvd q q.poly q.degLe (by simp) h z (by simpa)⟩

theorem rk_multiples (l : t ≤ v) (l' : v ≤ Nat.card κ) : rk (𝒜.multiples κ v m) = v - t := by
  have e : (𝒜.rem κ m).image (𝒜.polys κ v) = 𝒜.polys κ t := le_antisymm (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.rem_mem_polys q x))
    fun x h => Lin.Map.mem_image.2 ⟨x, 𝒜.polys_mono l h, 𝒜.rem_of_mem q h⟩
  have h := (𝒜.rem κ m).rk_exact (𝒜.polys κ v)
  rw [e, 𝒜.rk_polys q.nonneg (l.trans l'), 𝒜.rk_polys (q.nonneg.trans l) l'] at h
  exact eq_sub_of_add_eq h

end

theorem rk_kernel (p : Powers R c) (z : 0 ≤ ε) (l : ε ≤ v) (l' : v ≤ Nat.card κ) : rk (𝒜.kernel κ v c ε) = v - ε := by
  rw [𝒜.kernel_eq p z, 𝒜.rk_multiples (.root p z) l l']

theorem jet_mul (q : Powers R c) (p : IsPoly R f) (d : Q.DegLe f r) (h : x ∈ 𝒜.polys κ v) (z : 0 ≤ v) (l : v + r ≤ Nat.card κ) :
    𝒜.jet κ c ε (𝒜.mul κ f x) = 𝒜.cut κ ε (𝒜.mul κ (fun i => taylor c (f i)) (𝒜.jet κ c ε x)) := by
  have o := IsOper.mul ((IsOper.taylor q).poly p)
  conv_lhs => rw [jet, 𝒜.oper_mul (.jet q _) p d h z l]
  rw [cut_eq, rem, mul, 𝒜.oper_oper_cut (.cut _) o, 𝒜.oper_jet ((IsOper.cut _).comp ((IsOper.cut _).comp o)) q]; apply DFunLike.congr_fun
  refine 𝒜.oper_congr_cut ((IsOper.jet q _).comp (.mul p)) (.of_forall fun i p _ => ?_)
  rw [taylor_mul, ← modByMonic_eq_of_dvd_sub (monic_X_pow (Q.len ε i)) (_root_.mul_sub (taylor c (f i)) .. ▸ (dvd_modByMonic_sub (taylor c p) (X ^ Q.len ε i)).mul_left _)]
  simp [cut_cut_eq, min_comm, min_left_comm]

section
variable {s : Finset α} {m : α → τ → Qbar[X]} {t : α → ℝ} (q : ∀ j ∈ s, IsMonic R Q (m j) (t j)) (d : (s : Set α).Pairwise fun j k => Bezout R (m j) (m k))
include q d

theorem exists_chinese : ∃ T : α → τ → Qbar[X] → Qbar[X], (∀ j ∈ s, IsOper R (T j)) ∧
    (∀ x, ∑ j ∈ s, 𝒜.oper κ κ (T j) (𝒜.rem κ (m j) x) = 𝒜.rem κ (fun i => ∏ j ∈ s, m j i) x) ∧
    (∑ j ∈ s, t j ≤ Nat.card κ → ∀ y : α → κ → L.M, ∀ k ∈ s, 𝒜.rem κ (m k) (∑ j ∈ s, 𝒜.oper κ κ (T j) (y j)) = 𝒜.rem κ (m k) (y k)) := by
  classical
  obtain ⟨e, p, h⟩ := exists_idempotents (fun j h => (q j h).poly) d
  have M := IsMonic.prod q
  have o j h := M.rem.comp (.mul (p j h))
  refine ⟨_, o, fun x => ?_, fun l y k n => ?_⟩
  · have o' j h := (o j h).comp (q j h).rem
    rw [sum_congr rfl fun j h => 𝒜.oper_rem (o j h) (q j h) x, ← Lin.Map.sum_apply, ← 𝒜.oper_sum o', rem]; refine 𝒜.oper_ext fun i f => ?_
    exact (map_sum (modByMonicHom _) ..).symm.trans (modByMonic_eq_of_forall d (fun j h => (q j h).1 i) fun k l =>
      (dvd_add (h i (fun j => f %ₘ m j i) k l) (dvd_modByMonic_sub f _)).trans (dvd_of_eq (by ring)))
  rw [map_sum, ← sum_ite_eq_of_mem s k (fun j => 𝒜.rem κ (m k) (y j)) n]
  refine sum_congr rfl fun j n' => ?_
  rw [rem, 𝒜.oper_oper_on (q k n).rem (o j n') ((𝒜.polys_eq_top le_rfl).ge trivial) (Q.ratio_len (Nat.cast_nonneg _)) M.ratio
    (.of_forall fun i p _ => (degree_modByMonic_lt _ (M.1 i)).trans_le degree_le_natDegree) l]
  have key i f : (e j i * f %ₘ ∏ j ∈ s, m j i) %ₘ m k i = (if k = j then f else 0) %ₘ m k i := modByMonic_eq_of_dvd_sub ((q k n).1 i)
    ((dvd_add ((dvd_prod_of_mem (m · i) n).trans (dvd_modByMonic_sub (e j i * f) _)) (h i (if · = j then f else 0) k n)).trans
      (dvd_of_eq (by simp only [mul_ite, mul_zero, sum_ite_eq_of_mem' _ _ _ n']; ring)))
  simp only [key]; split_ifs <;> simp

theorem rem_prod_mem_iff (o : 𝒜.Stable Y) : 𝒜.rem κ (fun i => ∏ j ∈ s, m j i) x ∈ Y.pow κ ↔ ∀ j ∈ s, 𝒜.rem κ (m j) x ∈ Y.pow κ :=
  let ⟨_, a, e, _⟩ := 𝒜.exists_chinese (κ := κ) q d
  ⟨fun h j n => by rw [← 𝒜.rem_rem (q j n) (.prod q) (.of_forall fun i => dvd_prod_of_mem (m · i) n)]; exact 𝒜.oper_mem (q j n).rem o h,
    fun h => by rw [← e]; exact sum_mem fun j n => 𝒜.oper_mem (a j n) o (h j n)⟩

end

section
variable {s : Finset α} {c : α → Qbar} {ε : α → ℝ} (p : ∀ j ∈ s, Powers R (c j)) (z : ∀ j ∈ s, 0 ≤ ε j) (d : (s : Set α).Pairwise fun j k => Distinct R (c j) (c k))
include p z

include d

theorem rem_equation_mem_iff (o : 𝒜.Stable Y) : 𝒜.rem κ (Q.equation s c ε) x ∈ Y.pow κ ↔ ∀ j ∈ s, 𝒜.jet κ (c j) (ε j) x ∈ Y.pow κ :=
  (𝒜.rem_prod_mem_iff (fun j n => .root (p j n) (z j n)) (fun j n k n' e => .root (p j n) (p k n') (d n n' e)) o).trans
    (forall₂_congr fun j n => (𝒜.jet_mem_iff (p j n) (z j n) o).symm)

theorem rem_equation_eq_zero_iff : 𝒜.rem κ (Q.equation s c ε) x = 0 ↔ ∀ j ∈ s, 𝒜.jet κ (c j) (ε j) x = 0 := by
  simpa only [mem_bot_pow] using 𝒜.rem_equation_mem_iff (x := x) p z d (Class.bot _)

theorem mem_of_jets (o : 𝒜.Stable Y) (h : x ∈ 𝒜.polys κ (∑ j ∈ s, ε j)) (k : ∀ j ∈ s, 𝒜.jet κ (c j) (ε j) x ∈ Y.pow κ) : x ∈ Y.pow κ :=
  𝒜.rem_of_mem (.equation p z) h ▸ (𝒜.rem_equation_mem_iff p z d o).2 k

theorem eq_zero_of_jets (h : x ∈ 𝒜.polys κ (∑ j ∈ s, ε j)) (k : ∀ j ∈ s, 𝒜.jet κ (c j) (ε j) x = 0) : x = 0 :=
  𝒜.rem_of_mem (.equation p z) h ▸ (𝒜.rem_equation_eq_zero_iff p z d).2 k

end

def Kills (d : τ → Qbar) : Prop := R d ∧ 𝒜.act (fun i => d i • 1) = 0

omit [Ranked L] in
theorem oper_eq_of_kills {d S U} (k : 𝒜.Kills d) (h : IsOper R S) (h' : IsOper R U) (e : ∀ᶠ i in τ.𝒰, ∀ p, S i p + C (d i) * U i p = T i p) :
    𝒜.oper κ κ' T = 𝒜.oper κ κ' S := by
  have o := (IsOper.mul (.const k.1)).comp h'
  rw [← 𝒜.oper_congr (h.add o) e, 𝒜.oper_add h o]; ext; simp [𝒜.oper_C_mul k.1 h', k.2]

omit [Ranked L] in
theorem rem_rem_of_kills {d} (k : 𝒜.Kills d) (q : IsMonic R Q m t) (q' : IsMonic R Q m' r) (p : IsPoly R f) (e : ∀ᶠ i in τ.𝒰, m i ∣ m' i - C (d i) * f i) (x) :
    𝒜.rem κ m (𝒜.rem κ m' x) = 𝒜.rem κ m x := by
  refine (𝒜.oper_rem q.rem q' x).trans (DFunLike.congr_fun (x := x) (𝒜.oper_eq_of_kills (T := fun i p => p %ₘ m i) k (q.rem.comp q'.rem) (q.rem.comp ((IsOper.mul p).comp q'.quo))
    (e.mono fun i e p => ?_))).symm
  rw [← smul_eq_C_mul, ← smul_modByMonic, ← add_modByMonic, smul_eq_C_mul]
  exact modByMonic_eq_of_dvd_sub (q.1 i) (e.trans ⟨-(p /ₘ m' i), by rw [modByMonic_eq_sub_mul_div]; ring⟩)

theorem rem_pow {n} (p : Powers R c) (h : Q.Ratio n ε) : (𝒜.rem κ fun i => (X - C c) ^ n i) = 𝒜.rem κ (Q.root c ε) := by
  simpa only [(taylor_div_mod ..).2, taylor_taylor, neg_add_cancel, taylor_zero] using!
    𝒜.oper_cut_congr (κ := κ) (κ' := κ) (.taylor p.neg) (.taylor p) h (Q.ratio_len (IsMonic.pow p h).nonneg)

theorem dist_multiples_le {m''} (q : IsMonic R Q m t) (q' : IsMonic R Q m' t) (q'' : IsMonic R Q m'' (t + θ)) (z : 0 ≤ θ) (l : t ≤ v) (l' : v ≤ Nat.card κ)
    (h : ∀ x, 𝒜.rem κ m (𝒜.rem κ m'' x) = 𝒜.rem κ m x) (h' : ∀ x, 𝒜.rem κ m' (𝒜.rem κ m'' x) = 𝒜.rem κ m' x) :
    dist (𝒜.multiples κ v m) (𝒜.multiples κ v m') ≤ 2 * θ := by
  have k : 𝒜.multiples κ v m'' ≤ 𝒜.multiples κ v m ⊓ 𝒜.multiples κ v m' := fun x => by
    simp only [multiples, Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot]; rw [← h, ← h']; simp +contextual
  have low : v - (t + θ) ≤ rk (𝒜.multiples κ v m'') :=
    (le_total (t + θ) v).elim (fun l => (𝒜.rk_multiples q'' l l').ge) fun l => (sub_nonpos.2 l).trans (rk_nonneg _)
  rw [dist_eq_rk]; linarith [rk_mono k, 𝒜.rk_multiples q l l', 𝒜.rk_multiples q' l l', rk_sup_add_inf (𝒜.multiples κ v m) (𝒜.multiples κ v m')]

end RankTwoForms.Planes.Acts
