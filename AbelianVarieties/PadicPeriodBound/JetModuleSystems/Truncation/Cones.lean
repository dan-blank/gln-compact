import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.LaurentMatrices
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ProductsAndReading

open Filter Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices Hadamard S
variable {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]
def Sh (f : X → Y) : Prop := LipschitzWith 1 f ∧ (∀ x, nrm (f x) = nrm x) ∧ ∀ (c : ℝ≥0) x, f (c • x) = c • f x
theorem Sh.of {f : X → Y} (h : Iso f) : Sh f := ⟨h.1.lipschitz, h.nrm_eq, h.smul⟩
theorem Sh.ip {f : X → Y} (h : Sh f) (x y) : ip x y ≤ ip (f x) (f y) := inner_le_of_short_map h.1 h.2.1 x y
omit [Hadamard X] [Hadamard Y] in
theorem Sh.comp {Z : Type*} [MetricSpace Z] [HCone Z] {g : Y → Z} {f : X → Y} (k : Sh g) (h : Sh f) : Sh fun x => g (f x) :=
  ⟨(k.1.comp h.1).weaken (one_mul _).le, fun x => (k.2.1 _).trans (h.2.1 x), fun c x => (congrArg g (h.2.2 c x)).trans (k.2.2 _ _)⟩
theorem Sh.dist_eq {f : X → Y} (h : Sh f) {x y} (l : HCone.ip (f x) (f y) ≤ HCone.ip x y) : dist (f x) (f y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, h.2.1, h.2.1, le_antisymm l (h.ip x y)]
theorem Sh.box {f : X → Y} (h : Sh f) {x y} (l : HCone.ip (f x) (f y) ≤ HCone.ip x y) : f (x ⊞₂ y) = f x ⊞₂ f y :=
  map_box h.1 h.2.2 (h.dist_eq l)
omit [Hadamard X] in
theorem eq_of_norm_sq_add_le_two_mul_inner {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * ip x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq x y]) (sq_nonneg _)))
omit [Hadamard X] in
theorem norm_le_of_norm_sq_le_inner {x y : X} (h : nrm x ^ 2 ≤ ip x y) : nrm x ≤ nrm y := by
  by_contra n
  nlinarith [(le_abs_self _).trans (abs_coneInner_le x y), nrm_nonneg x, nrm_nonneg y, not_le.1 n]
omit [Hadamard X] in
theorem eq_of_nrm_le {x y : X} (h : nrm x ^ 2 ≤ ip x y) (l : nrm y ≤ nrm x) : x = y :=
  eq_of_norm_sq_add_le_two_mul_inner (by linarith [pow_le_pow_left₀ (nrm_nonneg y) l 2])
theorem inner_boxAdd_self (x y : X) : ip x (x ⊞₂ y) = nrm x ^ 2 + ip x y := by
  have := dist_sq_eq x (x ⊞₂ y)
  rw [dist_box_self, nrm_box_sq] at this; linarith
theorem isClosed_convex_inner_halfspace (n : X) (c : ℝ) : IsClosed {z | c ≤ ip n z} ∧ GConvex {z | c ≤ ip n z} :=
  ⟨isClosed_le continuous_const (continuous_coneInner.comp (.prodMk_right n)), fun x hx y hy t ht => le_trans (by
    nlinarith [mul_le_mul_of_nonneg_left (show c ≤ _ from hx) (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left (show c ≤ _ from hy) ht.1])
    (gconcave_inner n x y t ht)⟩

section
variable {Γ : Set (X → X)} (h : ∀ g ∈ Γ, Sh g) {x n : X}
include h
theorem cone_and_isClosed_fixedPoints : IsClosedUnderAddSmul {y | ∀ g ∈ Γ, g y = y} ∧ IsClosed {y | ∀ g ∈ Γ, g y = y} :=
  ⟨⟨fun g k => nrm_eq_zero.1 (((h g k).2.1 _).trans nrm_zero), fun c y a g k => by rw [(h g k).2.2, a g k],
    fun y a z c g k => by rw [(h g k).box (by rw [a g k, c g k]), a g k, c g k]⟩, by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun g k => isClosed_eq (h g k).1.continuous continuous_id⟩
variable {Γ' : Set (Y → Y)} (h' : ∀ g ∈ Γ', Sh g) {f : X → Y}
include h'
end
section
variable {n y y' : X} (a : ip n y = 0) (a' : ip n y' = 0) (c : ip n (y ⊞₂ y') ≤ 0)
include a a' c
theorem perp_add : ip n (y ⊞₂ y') = ip n y + ip n y' := le_antisymm (by linarith) (coneInner_box_superadditive _ _ _)
theorem inner_orthogonalSum_eq : ip y' (y ⊞₂ n) = ip y' y := by rw [cone_inner_add_swap (perp_add a a' c), coneInner_comm y' n, a', add_zero]
theorem flat3 : (y ⊞₂ n) ⊞₂ y' = (y ⊞₂ y') ⊞₂ n := by
  have p := inner_orthogonalSum_eq a a' c
  have q := perp_add a a' c
  have e₁ := coneInner_box_superadditive ((y ⊞₂ n) ⊞₂ y') (y ⊞₂ y') n
  have e₂ := coneInner_box_superadditive ((y ⊞₂ n) ⊞₂ y') y y'
  have e₃ := coneInner_box_superadditive y (y ⊞₂ n) y'
  have e₄ := coneInner_box_superadditive y' (y ⊞₂ n) y'
  have e₅ := coneInner_box_superadditive n (y ⊞₂ n) y'
  have e₆ := coneInner_box_superadditive n y n
  rw [coneInner_comm _ n] at e₁
  rw [coneInner_comm _ y, coneInner_comm _ y'] at e₂
  rw [inner_boxAdd_self] at e₃
  rw [coneInner_self] at e₄ e₆
  refine eq_of_norm_sq_add_le_two_mul_inner ?_
  simp only [nrm_box_sq]
  rw [coneInner_comm _ y', coneInner_comm y n, coneInner_comm (y ⊞₂ y') n] at *
  linarith [coneInner_comm y y']
end
end JetModuleSystems
