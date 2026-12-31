import GaussianModel.Arakelov.GradedModules.Index
import GaussianModel.Arakelov.GradedModules.HereditaryClosures

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes Filter Topology
open GaussianVarieties (Qbar)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal NNReal

section
variable {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r w : ℕ} {x : 𝒜.Axes r} {μ : Gauge Λ} {𝒦 : Set (𝒜.Mod Λ)} {T : 𝒜.Mod Λ} {a e : G}

@[simps] def toCentral (s : Subring.center A) (h : s.1 ∈ 𝒜.deg e) : 𝒜.Central := ⟨e, s, h, (Subring.mem_center_iff.1 s.2 · |>.symm)⟩

theorem exists_killed (k : Stable 𝒦) (t : T ∈ x.torsion μ 𝒦 w) (s : ι → 𝒜.Central) (h : ∀ j, ∀ a ∈ x.ball (w + r + 1), ∀ z, T.act (a - (s j).deg) a (s j).val z = 0) :
    ∃ S ∈ x.torsion μ 𝒦 w, (∀ j, S.Kills .univ (s j).deg (s j).val) ∧ ∀ a ∈ x.ball w, S.length μ a = T.length μ a := by
  obtain ⟨I, e⟩ : ∃ I : T.Sub, ∀ a, I a = ⨆ j, (times T (s j) a).range := ⟨⨆ j, (times T (s j)).range, by simp⟩
  have bij (a i) : Bijective (I.proj a) := ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans ((e a).trans (iSup_eq_bot.2 fun j =>
    (range_times (sub_add_cancel ..)).trans (LinearMap.range_eq_bot.2 (LinearMap.ext (h j a i)))))), Submodule.mkQ_surjective _⟩
  have eq (a) (i : a ∈ x.ball w) : I.quot.length μ a = T.length μ a := (μ.congr (.ofBijective _ (bij a (widen i)))).symm
  exact ⟨I.quot, ⟨k.quotient t.1 I, (Regular.congr _ fun _ i V => have := card_le V; bij _ (move i #V)).1 t.2.1, fun a i => (eq a i).trans_ne (t.2.2 a i)⟩,
    fun j a _ b q => Quot.ind fun z => (Submodule.Quotient.mk_eq_zero _).2 ((e b).ge (Submodule.mem_iSup_of_mem j ((range_times q).ge ⟨z, rfl⟩))), eq⟩
end

variable (R : Type) [Ring R] [Algebra Qbar R] [Theta.Multipliers R] (r w : ℕ)

theorem supports : ∃ (n : ℕ) (C : ℝ≥0) (κ : Fin (r + 1) → ℝ), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G), x.IsRegular → ρ.Closed 𝒦 →
    (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∀ T ∈ x.torsion μ 𝒦 n, ∃ S : Option (Fin J) → 𝒜.Mod Λ,
    (∀ j, S j ∈ x.torsion μ 𝒦 (w + r)) ∧ (∀ j, (S (some j)).Kills .univ (D j) (s j)) ∧
    (∀ a ∈ x.ball w, T.len μ a = ∑ i, κ i * ∑ j, (S j).len μ (a + i.1 • x.unit)) ∧
    ∀ a ∈ x.ball (w + r), ∑ j, (S j).length μ a ≤ C * T.size μ (x.near n {a}) ∧
      (S none).length μ a ≤ C * ⨆ b ∈ x.near n {a}, μ (T.act (b - ∑ j, D j) b (∏ j, s j).1).range ⊥ := by
  obtain ⟨c, ends⟩ := Theta.exists_ends R r
  obtain ⟨k, N, chain⟩ := exists_chain r c (w + r + r + 1)
  obtain ⟨K, lin, ends⟩ := ends N
  obtain ⟨κ, n, _, product⟩ := exists_product lin (N + w + r + k)
  refine ⟨n, (r + 1) * card (K.cx.V 1), κ, fun {G A Λ _ _ _ 𝒜} x ρ μ 𝒦 J s D reg closed mem ⟨e, cone, sum⟩ T t => ?_⟩
  obtain ⟨H, her⟩ := ends x ρ reg
  obtain ⟨reg, len⟩ := product H t.2.1
  replace len := len μ t.2.2
  obtain ⟨M, anti, reg, all⟩ := chain (fun j => if h : j < J then central H (toCentral _ (mem ⟨j, h⟩).1) else 1) (fun j => if h : j < J then e ⟨j, h⟩ else 0) J
    (hereditary her) (reg.mono window_mono) (fun j => by split; exacts [cone _, by simp]) (by simpa [sum_range] using sum)
  have st := closed.stable.back (H := H)
  have fin {a} (i : a ∈ x.ball (w + r)) (I J : Submodule Λ (H.mod T a)) : μ I J ≠ ⊤ := ne_top_of_le_ne_top (len a (widen i)).1 (μ.mono le_top bot_le)
  choose S tor kills eq using fun j : Fin J => exists_killed (x := x) (μ := μ) (w := w + r) (T := back H ((M j).layer (M (j + 1)))) closed.stable
    ⟨st.quotient (st.mod (mem_back closed t.1) _) _, regular_back (((reg _).layer (reg _) (anti (by simp))).mono (window_mono (x := H.axes))),
      fun a i => (Sub.length_layer μ (M j) _).trans_ne (fin i _ _)⟩ (fun _ : Unit => toCentral _ (mem j).1) fun _ a i => Quot.ind fun z => by
      rw [back_act (toCentral _ (mem j).1).maps]; exact (Submodule.Quotient.mk_eq_zero _).2 (by
        have := (all a i).2.1 j j.2; rw [dite_eq_left j.2] at this; exact this ⟨z.1, z.2, rfl⟩)
  let S' (j : Option (Fin J)) := j.elim (back H (M J).mod) S
  replace tor : ∀ j, S' j ∈ x.torsion μ 𝒦 (w + r) := Option.rec ⟨st.mod (mem_back closed t.1) _, regular_back ((reg _).mono (window_mono (x := H.axes))),
    fun a i => (Sub.length_mod μ (M J)).trans_ne (fin i _ _)⟩ tor
  have total (a) (i : a ∈ x.ball (w + r)) : ∑ j, (S' j).length μ a = (H.mod T).length μ a := by
    rw [Fintype.sum_option, Mod.length.eq_1 (H.mod T), ← (all a (widen (x := x) i)).1, ← μ.add_of_le (anti J.zero_le a) bot_le, ← μ.sum_chain (X := (M · a)) fun _ _ l => anti l a,
      sum_range, add_comm]
    exact congrArg₂ _ (sum_congr rfl fun j _ => (eq j a i).trans (Sub.length_layer μ (M j) _)) (Sub.length_mod μ (M J))
  refine ⟨S', tor, (kills · ()), fun a i => (len a (widen i)).2.trans (sum_congr rfl fun j _ => congrArg _ ?_), fun a i => ?_⟩
  · exact (congrArg _ (total _ (move i j)).symm).trans (ENNReal.toReal_sum fun _ _ => (tor _).2.2 _ (move i j))
  push_cast; rw [total a i, mul_assoc, mul_assoc]
  refine ⟨le_mul_of_one_le_of_le le_add_self ((length_le μ).trans (mul_le_mul_right (length_le_size μ (mem_near (Set.mem_singleton a) _ rfl)) _)),
    (Sub.length_mod μ (M J)).trans_le (((all a (widen (x := x) i)).2.2 μ).trans (mul_le_mul_right ?_ _))⟩
  have m (t) := prod_mem (t := t) fun j _ => (mem j).1
  have prod (t) : ∏ j ∈ t, central H (toCentral _ (mem j).1) = central H (toCentral _ (m t)) := by
    induction t using Finset.cons_induction with
    | empty => ext <;> simp
    | cons j t n ih => rw [prod_cons, ih]; ext <;> simp [-cons_eq_insert]
  rw [show ∏ j ∈ range J, _ = central H (toCentral _ (m univ)) by simpa [prod_range] using prod univ, range_times (sub_add_cancel ..)]
  refine (rank_le μ (toCentral _ (m univ)).maps).trans (mul_le_mul_right (le_iSup₂_of_le (a + k • x.unit + K.tw 1 • x.unit)
    (mem_near (Set.mem_singleton a) (k + K.tw 1) (by module)) (congrArg₂ (rank · _ T μ ·) (sub_add_eq_add_sub ..) ?_).le) _)
  exact prod_induction s (fun f => ρ.copy f = f) (by simp +contextual) (by simp) fun j _ => (mem j).2

theorem count_le : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G) (c : G →₀ ℝ) (grid : Finset ι) (g : ι → G) (α : ℝ≥0∞),
    x.IsRegular → ρ.Closed 𝒦 → (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ↑c.support ⊆ x.ball w → (∀ a ∈ grid, g a ∈ x.ball w) →
    (∀ j, ∀ S ∈ x.torsion μ 𝒦 w, S.Kills .univ (D j) (s j) → ‖S.count μ c 0‖ₑ ≤ α * ∑ a ∈ grid, S.length μ (g a)) → ∀ T ∈ x.torsion μ 𝒦 n,
    ‖T.count μ c 0‖ₑ ≤ C * (α * ∑ a ∈ grid, T.size μ (x.near n {g a}) + ∑ a ∈ c.support, ‖c a‖ₑ * ⨆ b ∈ x.near n {a}, rank (b - ∑ j, D j) b T μ (∏ j, s j).1) := by
  obtain ⟨n, C, κ, h⟩ := supports R r w
  refine ⟨r + n, (∑ i, ‖κ i‖₊) * C, fun {G A Λ ι _ _ _ 𝒜} x ρ μ 𝒦 J s D c grid g α reg closed mem narrow supp ball hyp T t => ?_⟩
  obtain ⟨S, tor, kills, len, le⟩ := h x ρ μ 𝒦 s D reg closed mem narrow T ⟨t.1, t.2.1.mono window_mono, fun a i => t.2.2 a (widen i)⟩
  have : T.count μ c 0 = ∑ i, κ i * ∑ j, ((S j).twist (i.1 • x.unit)).count μ c 0 := by
    simp only [mul_sum] at len ⊢
    rw [sum_comm]; simp only [← sum_twists]; rw [sum_comm]
    exact sum_congr rfl fun a i => by rw [← mul_sum, sum_comm, ← len a (supp i)]; simp
  rw [this, ENNReal.coe_mul, mul_assoc]
  refine enorm_sum_mul fun i _ => ?_
  have sub (a) : x.near n {i.1 • x.unit + a} ⊆ x.near (r + n) {a} := near_near (m := r) (Set.singleton_subset_iff.2 (mem_near (Set.mem_singleton a) i (by module)))
  rw [Fintype.sum_option, add_comm, mul_add, mul_left_comm, mul_sum, mul_sum c.support]
  refine enorm_add_le_of_le ((enorm_sum_le_of_le _ fun j _ => hyp j _ (twist_mem closed.stable (tor _) i) fun a _ b e => kills j _ trivial _ (by rw [← e, add_assoc])).trans ?_)
    (enorm_sum_le_of_le _ fun a m => ?_)
  · rw [← mul_sum, sum_comm]
    exact mul_le_mul_right (sum_le_sum fun a m => le_trans (by rw [Fintype.sum_option]; exact le_add_self)
      ((le _ (move (ball a m) i (by module))).1.trans (mul_le_mul_right (size_mono μ (sub _)) _))) _
  · rw [enorm_mul, mul_left_comm, zero_add, Real.enorm_of_nonneg (len_nonneg μ)]
    exact mul_le_mul_right (ENNReal.ofReal_toReal_le.trans ((le _ (move (supp m) i (by module))).2.trans (mul_le_mul_right (biSup_mono (sub a)) _))) _

theorem count_le_of_tendsto : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G) (c : G →₀ ℝ) (grid : Finset G) (α : ℝ≥0),
    x.IsRegular → ρ.Closed 𝒦 → (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∑ j, D j = 0 → ↑c.support ⊆ x.ball w → ↑grid ⊆ x.ball w →
    (∀ j, ∀ S ∈ x.torsion μ 𝒦 w, S.Kills .univ (D j) (s j) → ‖S.count μ c 0‖ₑ ≤ α * ∑ a ∈ grid, S.length μ a) →
    ∀ T ∈ x.torsion μ 𝒦 n, (∀ a ∈ x.ball n, Tendsto (fun k : ℕ => μ (T.act a a ((∏ j, s j).1 ^ k)).range ⊥) atTop (𝓝 0)) →
      ‖T.count μ c 0‖ₑ ≤ C * α * ∑ a ∈ grid, T.size μ (x.near n {a}) := by
  obtain ⟨m, B, inner⟩ := count_le R r w
  obtain ⟨n, C, outer⟩ := count_le R r (w + m)
  refine ⟨w + m + n, C * B * #(Icc (-m : ℤ) m), fun {G A Λ _ _ _ 𝒜} x ρ μ 𝒦 J s D c grid α reg closed mem narrow zero supp ball hyp T t lim => ?_⟩
  have mono {T m n} (t : T ∈ x.torsion μ 𝒦 n) (l : m ≤ n) : T ∈ x.torsion μ 𝒦 m := ⟨t.1, t.2.1.mono window_mono, fun a i => t.2.2 a (widen i)⟩
  have key (k) := outer x ρ μ 𝒦 (fun _ : Fin k => ∏ j, s j) 0 c (grid ×ˢ Icc (-m : ℤ) m) (fun p => p.1 + p.2 • x.unit) (B * α) reg closed
    (fun _ => ⟨cast (prod_mem fun j _ => (mem j).1) zero, prod_induction s (fun f => ρ.copy f = f) (by simp +contextual) (by simp) fun j _ => (mem j).2⟩)
    ⟨0, by simp [x.unit_mem]⟩ (supp.trans window_mono) (fun p i => have ⟨i, j⟩ := mem_product.1 i; have := mem_Icc.1 j; move (ball i) p.2) (fun _ S t kills => by
      have this (b) : rank (b - ∑ j, D j) b S μ (∏ j, s j).1 = 0 := μ.eq_zero fun _ ⟨z, e⟩ => e ▸ kills _ trivial b (by simp [zero]) z
      refine (inner x ρ μ 𝒦 s D c grid id α reg closed mem narrow supp ball hyp S (mono t (by omega))).trans ?_
      simp only [this, ENNReal.iSup_zero, mul_zero, sum_const_zero, add_zero, mul_assoc, sum_product]
      gcongr; exact iSup_le_sum) T (mono t (by omega))
  simp only [Pi.zero_apply, sum_const_zero, sub_zero, prod_const, card_fin] at key
  refine (ge_of_tendsto' (x := atTop) (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (tendsto_finsetSum _ fun a i => ENNReal.Tendsto.const_mul (b := 0) ?_ (.inr enorm_ne_top)))
    (.inr ENNReal.coe_ne_top)) key).trans ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ bot_le fun _ => iSup_le_sum
    exact sum_const_zero (M := ℝ≥0∞) (s := Icc (-n : ℤ) n) ▸ tendsto_finsetSum _ fun j k => have := mem_Icc.1 k; lim _ (move (supp i) j)
  simp only [mul_zero, sum_const_zero, add_zero, sum_product]
  grw [sum_le_sum fun a _ => sum_le_card_nsmul (Icc (-m : ℤ) m) _ (T.size μ (x.near (w + m + n) {a})) fun j k =>
    size_mono μ (near_near (m := m) (n := n) (Set.singleton_subset_iff.2 (mem_near (Set.mem_singleton a) j rfl (mem_Icc.1 k))))]
  simp only [nsmul_eq_mul, ← mul_sum]; push_cast; exact Eq.le (by ring)

end Arakelov.Layers.Inner
