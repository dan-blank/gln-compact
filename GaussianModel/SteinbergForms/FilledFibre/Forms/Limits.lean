import GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

namespace Frames
variable {Y : Frames n K} {D : Divisor n} {a : Y.Pt → Bop K} {S : Set Site} {J A : Type} [Fintype J] [Countable A]

namespace List
variable (v : Y.List)

theorem length_le_add (s t s' t' a) : v.length s t a ≤ v.length s' t' a + (|s - s'| + |t - t'|) := by
  have b (s t : ℝ) : len (ball s : K.Mod Unit) (ball t) ≤ |t - s| := by simpa using len_inf_ball_le (⊤ : K.Mod Unit) s t
  refine (v.mean.mono (g := fun y => lenIn s' t' (a y) + (|s - s'| + |t - t'|)) fun y => ?_).trans_eq (by simp [length])
  unfold lenIn
  linarith [len_triangle ((a y).lattice ⊓ ball s) ((a y).lattice ⊓ ball s') (ball t), len_triangle ((a y).lattice ⊓ ball s') (ball t') (ball t),
    len_inf_inf (a y).lattice (ball s) (a y).lattice (ball s'), len_self (a y).lattice, b s s', b t' t, abs_sub_comm s s']

theorem depth_le_add (D s t a) : v.depth D s a ≤ v.depth D t a + |s - t| := (v.length_le_add _ _ (-v.height D) (t - v.height D) a).trans_eq (by simp [depth])
@[fun_prop] theorem continuous_depth (D a) : Continuous fun t => v.depth D t a := (LipschitzWith.of_le_add (v.depth_le_add D · · a)).continuous

variable {v} in
theorem Integral.length_eq (h : v.Integral D a) {s} (l : s ≤ -v.height D) (θ) : v.length s (θ - v.height D) a = v.depth D θ a :=
  v.mean.congr_ae <| h.vanishes.ae.mono fun _ h => by rw [zero_sub] at h; rw [lenIn_eq h, lenIn_eq (h.trans (ball_le_ball l))]
end List

namespace Vertex
variable (v : Y.Vertex) [v.Good]

theorem exists_of_near {D : J → Divisor n} (E : Divisor n) {c : A → J → Y.Pt → Bop K} {f : A → Y.Pt → Bop K} (s t : A → ℝ) (φ : A → ℝ → ℝ)
    (cS : S.Countable) (hc : ∀ i j, c i j ∈ Y.ring) (hf : ∀ i, f i ∈ Y.ring) (cont : ∀ i, Continuous (φ i))
    (h : ∀ u : Finset A, ∀ δ > 0, ∃ (ε : ℝ) (p : _) (q : J → _), |ε| ≤ δ ∧ (v.Integral (ε • E) p ∧ Off S p) ∧
      (∀ j, v.Integral (D j + ε • E) (q j) ∧ Off S (q j)) ∧ 1 - δ ≤ v.depth (ε • E) 1 p ∧
        ∀ i ∈ u, φ i (v.length (s i - ε * v.height E) (t i - ε * v.height E) (∑ j, c i j * q j - f i * p)) ≤ δ) :
    ∃ a : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (a j) ∧ Off S (a j)) ∧ ∀ i, φ i (v.length (s i) (t i) (∑ j, c i j * a j - f i)) ≤ 0 := by
  cases isEmpty_or_nonempty A; · exact ⟨0, fun _ => ⟨.zero, .zero⟩, isEmptyElim⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat A
  classical
  choose ε p q small hp hq full near using fun k : ℕ => h ((Finset.range k).image e) (1 / (k + 1)) Nat.one_div_pos_of_nat
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have lim : Tendsto ε (hyperfilter ℕ) (𝓝 0) := squeeze_zero_norm small z
  have shift {b : ℕ → _} (s t : ℝ) : Tendsto (fun k => v.length (s - ε k * v.height E) (t - ε k * v.height E) (b k) - v.length s t (b k)) (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => |ε k * v.height E| + |ε k * v.height E|) (fun k => abs_sub_le_iff.2 ?_)
      (by simpa using (lim.mul_const (v.height E)).abs.add (lim.mul_const (v.height E)).abs)
    constructor <;> refine sub_le_iff_le_add'.2 ((v.length_le_add ..).trans (add_le_add_right ?_ _)) <;> simp
  obtain ⟨a, ha, l⟩ := Good.limit (v := v) (c := c ∘ e) (f := f ∘ e) (hyperfilter ℕ) lim cS hp hq (by
    have : Tendsto (fun k => v.depth (ε k • E) 1 (p k)) (hyperfilter ℕ) (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using z.const_sub 1) tendsto_const_nhds full fun k => (v.length_le (by linarith) _).trans (by simpa using v.rank_le_one _)
    simpa [List.depth] using this.sub (shift (b := p) 0 1)) fun i =>
      let ⟨F, _, m⟩ := Y.exists_divisor (a := fun o : Option J => o.elim (f (e i)) (c (e i))) (Option.rec (hf _) (hc _)); ⟨F, m none, fun j => m (some j)⟩
  refine ⟨a, ha, onto.forall.2 fun i => ?_⟩
  have := (shift (b := fun k => ∑ j, c (e i) j * q k j - f (e i) * p k) (s (e i)) (t (e i))).add (l i (s (e i)) (t (e i)))
  simp only [Function.comp, sub_add_cancel, zero_add] at this
  exact le_of_tendsto_of_tendsto ((cont _).tendsto _ |>.comp this) z <| Nat.hyperfilter_le_atTop <|
    (eventually_gt_atTop i).mono fun k l => near k _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l))

omit [v.Good] in
theorem depth_one {θ : ℝ} (p : 0 ≤ θ) : v.depth 0 θ 1 = θ := by simp [List.depth, List.length, lenIn, len_ball_ball p]

theorem exists_limit {D : J → Divisor n} {q c : ℕ → J → Y.Pt → Bop K} {f : ℕ → Y.Pt → Bop K} (𝒰 : Ultrafilter ℕ) (cS : S.Countable)
    (h : ∀ k j, v.Integral (D j) (q k j) ∧ Off S (q k j)) (hc : ∀ i j, c i j ∈ Y.ring) (hf : ∀ i, f i ∈ Y.ring) :
    ∃ a : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (a j) ∧ Off S (a j)) ∧ ∀ i s t,
      Tendsto (fun k => v.length s t (∑ j, c i j * q k j - f i)) 𝒰 (𝓝 (v.length s t (∑ j, c i j * a j - f i))) := by
  simpa only [mul_one] using Good.limit (v := v) (D := D) (E := 0) (p := fun _ => 1) (q := q) (c := c) (f := f) 𝒰 tendsto_const_nhds cS
    (by simp [List.Integral.one]) (by simpa using h) (by simpa [List.depth] using v.depth_one zero_le_one) fun i =>
      let ⟨F, _, m⟩ := Y.exists_divisor (a := fun o : Option J => o.elim (f i) (c i)) (Option.rec (hf _) (hc _)); ⟨F, m none, fun j => m (some j)⟩

theorem exists_of_fractions {D : J → Divisor n} {F : A → Divisor n} (E : Divisor n) {c : A → J → Y.Pt → Bop K} {f : A → Y.Pt → Bop K} {t : A → ℝ}
    (cS : S.Countable) (hc : ∀ i j, c i j ∈ Y.forms (F i - D j)) (hf : ∀ i, f i ∈ Y.forms (F i))
    (h : ∀ u : Finset A, ∀ δ > 0, ∃ (ε : ℝ) (p : _) (q : J → _), |ε| ≤ δ ∧ (v.Integral (ε • E) p ∧ Off S p) ∧
      (∀ j, v.Integral (D j + ε • E) (q j) ∧ Off S (q j)) ∧ 1 - δ ≤ v.depth (ε • E) 1 p ∧
        ∀ i ∈ u, v.Vanishes (F i + ε • E) (t i) (∑ j, c i j * q j - f i * p)) :
    ∃ a : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (a j) ∧ Off S (a j)) ∧ ∀ i, v.Vanishes (F i) (t i) (∑ j, c i j * a j - f i) := by
  obtain ⟨a, ha, z⟩ := v.exists_of_near (A := A × ℕ) (D := D) E (c := (c ·.1)) (f := (f ·.1)) (-·.2) (fun i => t i.1 - v.height (F i.1)) (fun _ => id) cS
    (fun _ _ => ⟨_, hc ..⟩) (fun _ => ⟨_, hf _⟩) (fun _ => continuous_id) fun u δ d => by
      classical
      obtain ⟨ε, p, q, a, b, c, l, e⟩ := h (u.image Prod.fst) δ d
      exact ⟨ε, p, q, a, b, c, l, fun i m => (v.length_eq_zero (by simpa [sub_sub] using (e _ (Finset.mem_image_of_mem _ m)).ae) _).trans_le d.le⟩
  refine ⟨a, ha, fun i => ?_⟩
  have m : ∑ j, c i j * a j - f i ∈ Y.forms (F i) := sub_mem (sum_mem fun j _ => Y.mul_mem' (hc i j) (ha j).1.1) (hf i)
  obtain ⟨s, l⟩ := v.exists_ae_le m
  exact v.vanishes_of_length m (l.mono fun _ l => l.trans (ball_le_ball (neg_le.1 (Nat.le_ceil (-s))))) (z (i, _))

end Vertex
end Frames

end SteinbergForms.Filling
