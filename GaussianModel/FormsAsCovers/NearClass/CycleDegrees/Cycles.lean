import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.FibreComplexes

namespace FormsAsCovers.Near.Number

open Filter Tests Tests.Space Tests.Sheaves FormsAsCovers.Near.Cross
open MvPolynomial (X)

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {π : Patch Y k Λ} {w : Weight Λ} {U W B B' E Z u Ω : P → ℝ} {G : Fin k × Fin k → P → ℝ}

noncomputable def degree {T : Sheaves P} (F : T.Formal Ω) (π : Patch Y k Λ) (w : Weight Λ) (G : Fin k × Fin k → P → ℝ) (t : T.Ob → ℝ) : ℝ :=
  ∑ x, F.res (G x) (T.op (π.form w x.1 x.2) t)

theorem hasSum_cycles {A : Atlas Y k Λ ι L} (N : A.Net) {H m S c g} (bounded : N.Bounded H m) (b : A.Admits S Z c) (cv : Y.ConvexOn {p | 0 < Z p} (-Z))
    (r : N.Rapid S g) (dB : B ∈ Y.Div) (nB : 0 ≤ B') (le : B' ≤ B) (eq : ∀ p, 0 < Z p → B p ≤ B' p) (big : Below B Ω) {u : ℕ → P → ℝ}
    {G : ℕ → Fin k × Fin k → P → ℝ} (split : ∀ l, (A.patch (N.chart l)).IsSplit (u l) (G l))
    (part : ∀ l, (A.patch (N.chart l)).IsPart (A.weight (N.chart l) (N.part l * g)) B' (u l)) :
    ∀ᶠ T in Y.rich, ∀ F : T.Formal Ω, F.In (T.LiesOn Z) → ∀ a t x, T.IsTest (T.LiesOn Z) a t →
      HasSum (fun l => degree F (A.patch (N.chart l)) (A.weight (N.chart l) (N.part l * g)) (G l) (T.act x t)) (F.signed B (T.act x (N.test T g Z t))) := by
  filter_upwards [N.isTest bounded b cv r, N.isFar b r.smooth r.support, eventually_countable_forall.2 fun l => (split l).res_far (part l) b.div,
    eventually_div dB, eventually_div (part 0).div, Space.eventually_inf b.div (sub_mem dB (part 0).div)] with T ⟨_, sum⟩ far res d d' inf F on a t x test
  have q := T.thick_liesOn Z
  have add := q.additive_act (sum a t test).2.additive x
  have e : T.Eff (B - B') := ⟨sub_mem d d', sub_nonneg.2 le⟩
  have b₁ : Below B' Ω := big.mono fun p => abs_le_abs_of_nonneg (nB p) (le p)
  have b₂ : Below (B - B') Ω := big.mono fun p => abs_le_abs_of_nonneg (e.2 p) (sub_le_self _ (nB p))
  have both := on.res_add q add e ⟨d', nB⟩ b₂ b₁
  rw [sub_add_cancel, on.res_congr q e b₂ (s := 0) fun M a b => add.zero a ((inf M a b).mass_eq fun p => not_lt.1 fun l =>
    (eq p (lt_min_iff.1 l).1).not_gt (sub_pos.1 (lt_min_iff.1 l).2)), map_zero, zero_add] at both
  rw [on.signed_nonneg q add (nB.trans le), both]
  exact (q.hasSum_act (fun M m => q.hasSum_act (fun M m => ((sum a t test).1 M m).hasSum) x m) (T.todd B') (on ⟨d', nB⟩ b₁)).congr_fun fun l =>
    (res l _ _ _ ((q.exists_act test x).choose_spec.mono fun _ m => m.mono fun _ _ => inf_le_left) (isFar_act (far l a t test) x) (F.mono b₁)
      fun _ e b => on e (b.trans b₁)).symm

end FormsAsCovers.Near.Number
