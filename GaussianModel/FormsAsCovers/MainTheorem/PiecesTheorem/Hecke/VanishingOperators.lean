import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Cox (ob)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d) (B : (convex P).Convex) (Z : P → ℝ) (L : List (P → ℝ)) {H : (convex P).Convex}

def VanishesOnThickSheavesAt (Φ : Operator P) (b : Deg H) (r : ℝ) : Prop := ∀ c > 0, ∀ k : ℕ, Always X b r fun N h Y σ E ε => ∀ ⦃I⦄, IsShare σ E I h (supportFrameCostConst d) c (Y.all.rich H) →
  σ.Between (-(Real.pi / 4)) (1 / 4) I → (theory H Y).Kills (k • N • Z) (ob I) → |(theory H Y).op (points N L) (Φ _ euler) (ob I)| ≤ ε

def dead : Submodule ℝ (Operator P) where
  carrier := {Φ | ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = B → ∀ r > 0, VanishesOnThickSheavesAt X Z L Φ b r}
  zero_mem' := Eventually.of_forall (f := polars P) fun _ _ _ _ _ _ _ _ _ _ _ _ p => .of_forall fun _ _ _ _ _ _ _ _ _ k _ _ _ _ => by
    simpa using mul_nonneg p.le ((size_nonneg ..).trans k.1)
  add_mem' x y := by
    rw [Set.mem_ofPred] at *
    filter_upwards [x, y] with H x y big b e r r0 c p k ω lim ε q
    filter_upwards [x big e r r0 c p k lim _ (half_pos q), y big e r r0 c p k lim _ (half_pos q)] with N x y h a Y σ E m F f k I s n z
    grw [Pi.add_apply, Pi.add_apply, map_add, Pi.add_apply, abs_add_le, x a F f k s n z, y a F f k s n z, ← add_mul, add_halves]
  smul_mem' t _ x := by
    rw [Set.mem_ofPred] at *
    filter_upwards [x] with H x big b e r r0 c p k ω lim ε q
    obtain ⟨η, pos, le⟩ := exists_pos_mul_lt q |t|
    filter_upwards [x big e r r0 c p k lim _ pos] with N x h a Y σ E m F f k I s n z
    have := (size_nonneg ..).trans k.1
    grw [Pi.smul_apply, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, x a F f k s n z, ← mul_assoc, le]

variable {X B Z L} {Φ : Operator P} {Y : X.Over} {N : ℕ} {a r : ℝ} {b h : Deg H}

omit [Divisors P] in
theorem points_mul {T : Sheaves P} {t M} (k : T.IsTest (T.LiesOn Z) a t) (div : ∀ υ ∈ L, υ ⊔ 0 ∈ T.Div) (on : T.LiesOn Z M) :
    T.op (points N L) t M = N ^ L.length * T.op (points 1 L) t M := by
  induction L generalizing M with
  | nil => simp [points]
  | cons υ L i =>
    rw [List.forall_mem_cons] at div
    have e (N) : points N (υ :: L) = .X ((N : ℝ) • (υ ⊔ 0)) * points N L := rfl
    rw [e, e, op_mul, op_mul, (thick_liesOn Z).op_X_smul ((thick_liesOn Z).exists_op k _).choose_spec on div.1,
      (thick_liesOn Z).op_congr (χ' := (N ^ L.length : ℝ) • T.op (points 1 L) t) (fun _ => i div.2) _ on]
    simp [pow_succ', mul_assoc]

theorem exists_points (lines : ∀ υ ∈ L, υ ⊔ 0 ∈ Deg B) (eb : b.1 = B) (r0 : 0 < r) : ∃ K ≥ 0, ∀ ⦃N h⦄, Above b r N h → ∀ ⦃Y : X.Over⦄ (am : IsAmple (Y.all.rich H) h) ⦃a t⦄,
    (theory H Y).IsTest ((theory H Y).LiesOn Z) a t → (sized am).IsTest ((sized am).LiesOn Z) (K * a) ((theory H Y).op (points N L) t) := by
  have nef : b ∈ nefs H := show b.1 ∈ (convex P).Convex by rw [eb]; exact B.2
  induction L with
  | nil =>
    refine ⟨cost d r⁻¹, (Transport.cost_twist_constant_pos ..).le, fun N h ab Y am a t k => ?_⟩
    rw [points, List.map_nil, List.prod_nil, map_one]
    refine ⟨k.1, mul_nonneg (Transport.cost_twist_constant_pos ..).le k.2, fun m => (k.le m).trans ?_⟩
    rw [mul_comm _ a, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((size_polar _).ge.trans (size_le am.nef (.of_nef (g := polar H) H.2 (Set.mem_of_eq_of_mem
      (by rw [smul_sub r⁻¹ h, inv_smul_smul₀ r0.ne']) ((nefs H).smul_mem (inv_pos.2 r0).le (ab.polar nef r0)))) _)) k.2
  | cons υ L i =>
    obtain ⟨m, rest⟩ := List.forall_mem_cons.1 lines
    obtain ⟨⟨K, K0, k⟩, ⟨x, dom⟩, n, price⟩ := And.intro (i rest) (And.intro m (price_exists_degreeNormBound_eq_pow (Cox.const d 0)))
    let g : Deg H := ⟨_, deg_le (by rw [← eb]; exact b.2) m⟩
    refine ⟨(2 * max (max x 0 / r) 1) ^ n * K, by positivity, fun N h ab Y am a t l => ?_⟩
    rw [points, List.map_cons, List.prod_cons, op_mul, mul_assoc, ← price (sized am) rfl]
    exact (thick_liesOn Z).isTest_X (k ab am l) (le_max_right ..) ((sized_dom (g := (N : ℝ) • g) am ((ab.dom (G := g) r0 (le_max_right x 0)
      (.of_le nef (show (convex P).Dominates (x • b.1) g by rw [eb]; exact dom) (le_max_left ..))).congr rfl)).mono (le_max_left ..))

end FormsAsCovers.Summit.Hecke
