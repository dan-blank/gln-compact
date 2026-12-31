import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CycleRestriction
import GaussianModel.FormsAsCovers.NearClass.RealPlaces.RapidDecomposition
import GaussianModel.FormsAsCovers.NearClass.Archimedean.PolynomialLimit
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main

namespace FormsAsCovers.Infinity.True

open Grand Grand.Limit Filter Topology NumberField Finset Tests Tests.Space Tests.Sheaves Near Near.Copy Near.Arch
open FormsAsCovers.Graph (Pair IsDivisor IsGauss IsChains graph)
open FormsAsCovers.Tests.Flat (Label std frame)
open FormsAsCovers.Tests.Global (Charts space columns frames mark span spot Lattices size)
open MvPolynomial (X rename)
open scoped Matrix.Norms.Operator

noncomputable section

section

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k m : ℕ} {Y : Tests.Space P} {A : Tests.Atlas Y k Λ ι L} {S : Set L} {B H : P → ℝ}

theorem tendsto_test (N : A.Net) {a} (h : N.Bounded H m) (b : A.Admits S B a) (cv : Y.ConvexOn {p | 0 < B p} (-B)) {c : ℕ → ℝ} {g : ℕ → L → ℝ} {f}
    (sf : f ∈ A.smooth) (sg : ∀ i, g i ∈ A.smooth ∧ (g i).support ⊆ S) (sum : ∀ x, HasSum (fun i => c i * g i x) (f x))
    (fast : ∀ d, ∃ K : ℕ → ℝ, Summable (fun i => |c i| * K i) ∧ ∀ i, N.Decays (g i) d (K i)) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M →
      Tendsto (fun I => ∑ i ∈ range I, c i * N.test T (g i) B χ M) atTop (𝓝 (N.test T f B χ M)) := by
  let r (I : ℕ) := f - ∑ i ∈ range I, c i • g i
  have tail I x : HasSum (fun i => c (i + I) * g (i + I) x) (r I x) := by simpa [r] using (hasSum_nat_add_iff' I).2 (sum x)
  have small d : ∃ K : ℕ → ℝ, Tendsto K atTop (𝓝 0) ∧ ∀ I, N.Decays (r I) d (K I) := by
    obtain ⟨K, s, dec⟩ := fast d
    have p I : 0 ≤ ∑' i, |c (i + I)| * K (i + I) := tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (dec _).1.le
    refine ⟨_, add_zero (0 : ℝ) ▸ (tendsto_sum_nat_add fun i => |c i| * K i).add tendsto_one_div_add_atTop_nhds_zero_nat, fun I =>
      ⟨add_pos_of_nonneg_of_pos (p I) (by positivity), fun l x out => ?_⟩⟩
    refine ((tail I x).norm_le_of_bounded (((summable_nat_add_iff I).2 s).hasSum.div_const ((l + 1) ^ d)) fun i => ?_).trans
      (by gcongr; exact le_add_of_nonneg_right (by positivity))
    grw [Real.norm_eq_abs, abs_mul, (dec _).2 l x out, mul_div_assoc]
  have rapid I : N.Rapid S (r I) := ⟨sub_mem sf (sum_mem fun i _ => A.smooth.smul_mem (sg i).1 _), fun x ne => by_contra fun out => ne ((tail I x).unique (by
    simp [Function.notMem_support.1 (mt ((sg _).2 ·) out)])), fun d => (small d).elim fun _ k => ⟨_, k.2 I⟩⟩
  choose d E bound using N.exists_bound h
  choose K lim small using small
  filter_upwards [eventually_nef h.convex, eventually_countable_forall.2 fun I => N.linear h b cv (rapid I)
      ⟨(sg I).1, (sg I).2, fun d => (fast d).elim fun _ k => ⟨_, k.2 I⟩⟩ 1 (-c I),
    eventually_countable_forall.2 fun C => eventually_countable_forall.2 fun I => bound C b cv (rapid I).1 (rapid I).2 (small _ I)] with T nef lin bound a χ t M on
  obtain ⟨R, one, dom⟩ := T.exists_dom (T.mem_div nef)
  have eq I : ∑ i ∈ range I, c i * N.test T (g i) B χ M = N.test T f B χ M - N.test T (r I) B χ M := by
    induction I with
    | zero => simp [r]
    | succ I ih =>
      rw [sum_range_succ, ih, show r (I + 1) = (1 : ℝ) • r I + -c I • g I by simp only [r, sum_range_succ]; module, lin I a χ t M on]; ring
  have : Tendsto (fun I => N.test T (r I) B χ M) atTop (𝓝 0) := squeeze_zero_norm (fun I => (bound _ I rfl R a χ one dom.2 t).2.le on)
    (by simpa using (((lim (d T.C)).const_mul (E T.C * R ^ d T.C)).mul_const a).mul_const (T.mass M))
  simpa [eq] using this.const_sub (N.test T f B χ M)

end

variable {n N : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {S : Set P} {δ r : ℝ}

variable (N) in
def partFn (f : Parts n δ) (i : ℕ) : Lattices n N → ℝ := (span N '' frames n).indicator (push (mark N (f.h i).1) (f.w i))

variable (N) in
def AddsUp (f : Parts n δ) (F : Lattices n N → ℝ) : Prop := ∀ x, HasSum (fun i => f.c i * partFn N f i x) (F x)

variable (n N) in
theorem eventually_close (pos : 0 < r) : ∀ᶠ ε in 𝓝[>] 0, ∀ a : Matrix (Fin n) (Fin n) ℝ, n * dist (columns a) std ≤ ε → ‖a - 1‖ ≤ r ∧ |Real.log a.det| ≤ 1 / 5 ∧
    ∀ g : GL (Fin n) ℝ, g.1 = a → ∀ h ∈ frames n, ∀ x ∈ frames n, about (mark N h) g = span N x → (g, 1) ∈ frames n := by
  have lim : Tendsto columnsL.symm (𝓝 (std (n := n))) (𝓝 1) := Global.columns_one (n := n) ▸ columnsL.symm.continuous.tendsto _
  filter_upwards [Flat.eventually_near (((lim.sub_const 1).norm.eventually_le_const (u := r) (by simpa)).and
    (((((continuous_id.matrix_det.tendsto _).comp lim).log (by simp)).abs.eventually_le_const (u := 1 / 5) (by simp)).and (lim.eventually (Copy.eventually_linear n N))))]
    with ε near a le
  exact near (le.trans' (le_mul_of_one_le_left dist_nonneg (Nat.one_le_cast.2 NeZero.one_le)))

theorem eventually_parts {c τ} (K : Charts S (n := n) c τ N) : ∀ᶠ ε in 𝓝[>] 0, ∀ {δ} (f : Parts n δ), (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ ε) →
    (∀ i, partFn N f i ∈ K.atlas.smooth ∧ (partFn N f i).support ⊆ {x | |spot x| ≤ 1 / 5} ∧ (partFn N f i).support ⊆ K.core (f.h i).1 ∧
      ∀ p, 0 < (K.patch (f.h i).1).e p → partFn N f i (K.point (f.h i).1 p) = f.w i ((K.patch (f.h i).1).label p)) ∧
    ∀ d, ∃ C : ℕ → ℝ, Summable (fun i => |f.c i| * C i) ∧ ∀ i, K.net.Decays (partFn N f i) d (C i) := by
  filter_upwards [eventually_close n N (lt_min K.pos (by norm_num : (0 : ℝ) < 5⁻¹))] with ε close δ f supp
  replace close {i a} (ne : f.w i (columns a) ≠ 0) := close a (supp i _ ne)
  have narrow i : Narrow (f.w i) := fun a ne => (close ne).1.trans (min_le_right ..)
  have value i j p (q : 0 < (K.patch j).e p) : partFn N f i (K.point j p) = push (mark N (f.h i).1) (f.w i) (about (mark N j.1) (frame ((K.patch j).label p))) := by
    rw [about_mark]; exact Set.indicator_of_mem (Set.mem_image_of_mem _ (mul_mem j.2 ((K.isChart j).linear q))) _
  have label j p (q : 0 < (K.patch j).e p) : ‖(frame ((K.patch j).label p)).1 - 1‖ ≤ 5⁻¹ ∧ columns (frame ((K.patch j).label p)).1 = (K.patch j).label p :=
    ⟨by linarith [(K.isChart j).near q, K.small], by rw [(K.isChart j).frame q]; rfl⟩
  have basis {i x} (ne : partFn N f i x ≠ 0) : ∃ g, (g, 1) ∈ frames n ∧ span N ((f.h i).1.1 * (g, 1)) = x ∧ f.w i (columns g.1) ≠ 0 := by
    obtain ⟨⟨y, m, rfl⟩, ne⟩ := Set.indicator_apply_ne_zero.1 ne
    obtain ⟨g, e, ne⟩ := push_ne ne
    exact ⟨g, (close ne).2.2 g rfl _ (f.h i).1.2 y m e, by rwa [← about_mark], ne⟩
  refine ⟨fun i => ⟨fun j => ?_, fun x ne => ?_, fun x ne => ?_, fun p q => ?_⟩, fun d => ?_⟩
  · obtain ⟨_, k⟩ := (narrow i).exists_chart (N := N) (f.gentle i)
    obtain ⟨v, s, e⟩ := k (max 2 (max (size (f.h i).1.1.1) (size j.1.1))) (le_max_left ..) (mark N (f.h i).1) (mark N j.1)
      (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))
    exact ⟨.mk v (s.smooth.of_le one_le_two).locallyLipschitz, fun p q => ((value i j p q).trans ((e _ (label j p q).1).trans (congrArg v (label j p q).2))).symm⟩
  · obtain ⟨g, -, rfl, k⟩ := basis ne
    refine le_of_eq_of_le ?_ (close k).2.1
    rw [Global.spot_span, Prod.fst_mul, Units.val_mul, Matrix.det_mul, abs_mul, (f.h i).2]; simp
  · obtain ⟨g, -, e, ne⟩ := basis ne
    exact ⟨g, e, (close ne).1.trans (min_le_left ..)⟩
  · rw [value i _ p q, (narrow i).push_eq (label _ p q).1, (label _ p q).2]
  obtain ⟨M, decays⟩ := K.net_decays
  refine ⟨fun i => 4 ^ (M * d) * (i + 2) ^ (M * d), by simpa only [mul_left_comm] using (f.rapid (M * d)).mul_left (4 ^ (M * d)),
    fun i => decays _ _ _ (by positivity) fun x k => ?_⟩
  obtain ⟨g, m, rfl, ne⟩ := basis k
  refine ⟨_, mul_mem (f.h i).1.2 m, rfl, ?_⟩
  have := Global.size_pos ((f.h i).1.1 * (g, 1)).1
  have le : size ((f.h i).1.1 * (g, 1)).1 ≤ (i + 2) * 2 := Global.size_mul.trans (mul_le_mul ((f.size i).trans (by simp))
    (Global.size_le ((narrow i _ ne).trans (by norm_num))) (Global.size_pos _).le (by positivity))
  grw [partFn, Set.indicator_of_mem (Set.mem_image_of_mem _ (mul_mem (f.h i).1.2 m)), ← about_mark, (narrow i).push_eq (narrow i _ ne), (f.gentle i).abs_le, le]
  apply le_of_eq; dsimp only; rw [mul_one, ← mul_pow]; congr 1; ring

def Extends {X : Type} [Divisors X] {c τ} (K : Charts S (n := n) c τ N) (σ : P → X) (ζ : ℕ → Tests.Poly X) (F : Lattices n N → ℝ) (z W D : X → ℝ) : Prop :=
  letI B (p : S) := max (W (σ p)) 0
  ∀ G : X → ℝ, IsDivisor G → (∀ x, 0 < G x → z x = 0) → ∀ᶠ T in (space S).rich, ∀ a χ M, T.IsTest (T.LiesOn B) a χ →
    T.LiesOn B M ∨ T.IsTest (fun _ => True) a χ ∧ T.LiesOn (fun p => G (σ p)) M →
      Tendsto (fun j => T.op (rename (fun u (p : S) => u (σ p)) (ζ j)) χ M) atTop (𝓝 (T.res (fun p => D (σ p)) (K.net.test T F B χ) M))

variable [IsGauss (Fld n)]

end

end FormsAsCovers.Infinity.True
