import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.CodeChoice
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Rays

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open scoped Pointwise Polynomial

variable {K F I β : Type} [OpField K] [OpField F] [Fintype β] {ε : ℝ} {W : Set F} {n : ℕ}

theorem exists_hom (U : Ultrafilter I) [GaussianFoundations.Unbounded (U : Filter I)] (φ : K →ₒ F) : ∃ i : Power K U →ₒ Power F U, ∀ {b a}, Rep b a → Rep (φ <| b ·) (i a) := by
  have lift {b} {a : Power K U} (h : Rep b a) : ∃ y : Power F U, Rep (φ <| b ·) y :=
    ⟨_, Lies.of h.1 fun g e => funext fun ω => (map_smul φ ..).symm.trans (congrArg φ (congrFun e ω)), rfl⟩
  choose b r using exists_rep (R := K) (U := U)
  choose i h using fun a => lift (r a)
  have k {c a} (s : Rep c a) : Rep (φ <| c ·) (i a) := by
    obtain ⟨y, k⟩ := lift s
    rwa [← (k.eq_iff (h a)).2 (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [← map_sub] using (s.sub (r a)).tendsto))]
  have e {c a y} (s : Rep c a) (t : Rep (φ <| c ·) y) : i a = y := ((k s).eq_iff t).2 (by simp)
  exact ⟨⟨.mk' ⟨⟨i, e .one (by simpa using .one)⟩, fun x y => e ((r x).mul (r y)) (by simpa using (h x).mul (h y))⟩
    fun x y => e ((r x).add (r y)) (by simpa using (h x).add (h y)), fun g x => e ((r x).smul g) (by simpa using! (h x).smul g), rank_ringHom _⟩, k⟩

variable [Consts K F] [Algebra ℚ K] (P : Zero.Points K F)

attribute [local instance] Zero.Points.unbounded

abbrev points : Points K F :=
  { Ω := Power K P.W, Ω' := Power F P.W, algebra := algebraAlong ℚ (Power.diag P.W), j := _, p := P.p, generic := P.generic,
    i := (exists_hom P.W (emb K F)).choose, ρ := Power.diag P.W }

variable {P}

theorem exists_family {x y} (h : (points P).Comb W x y) : ∃ f, Rep f y ∧ (f, x) ∈ P.span W ∧ ∀ ω, f ω ∈ Submodule.span Kᵐᵒᵖ W := by
  induction h with
  | zero => exact ⟨0, .zero, zero_mem _, fun _ => zero_mem _⟩
  | add _ _ a b =>
    obtain ⟨g, p, q, r⟩ := b; obtain ⟨f, a, b, c⟩ := a
    exact ⟨_, a.add p, add_mem b q, fun ω => add_mem (c ω) (r ω)⟩
  | term a m =>
    obtain ⟨b, r⟩ := exists_rep (R := K) a
    exact ⟨_, (Rep.const _).mul ((exists_hom P.W (emb K F)).choose_spec r), P.mem_span m r, fun ω => Submodule.smul_mem _ (MulOpposite.op (b ω)) (Submodule.subset_span m)⟩

theorem sharp (h : P.Sees W (2 + Fintype.card β) n (ε / 2)) (p : 0 < (n : ℝ)) (q : 0 < ε) : (points P).Sharp β W n ε := by
  have this {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → κ → _} {y : ι → κ → _} (l : Fintype.card ι + Fintype.card κ ≤ 2 + Fintype.card β)
      (c : ∀ i j, (points P).Comb W (x i j) (y i j)) : |Mx.rk (.of y) - (∑ v ∈ .range n, Mx.rk (.of (x · · v))) / n| ≤ ε / 2 := by
    choose f r m _ using fun i j => exists_family (c i j)
    exact le_of_tendsto ((Rep.tendsto_rk r).sub_const _).abs (by simpa using h f x (.range n) l m (by simp))
  refine ⟨fun c l => ?_, fun {x y} c l => ?_⟩
  · have := (abs_le.1 (this (ι := Unit) (κ := Unit) (by simp) fun _ _ => c)).1
    simp only [Mx.rk_unit, Matrix.of_apply, rkOf_field, Finset.sum_range] at this
    linarith [(le_div_iff₀ p).2 l]
  have k : ∑ v ∈ .range n, Mx.rk (.of (x · · v)) ≤ n := (Finset.sum_le_sum fun v m => l v (Finset.mem_range.1 m)).trans (by simp)
  linarith [(abs_le.1 (this (by simp) c)).2, (div_le_one p).2 k]

end FormsAsCovers.Sheaf.Pigeon
