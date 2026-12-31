import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ProductsAndReading
import AbcConjecture.Foundations.HadamardValuedLattices.ProjectionLemmas

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

def IsClosedConvex (K : Set X) : Prop := IsClosed K ∧ GConvex K
def CC₂ (K : Set (X × Y)) : Prop := IsClosed K ∧ ∀ p ∈ K, ∀ q ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, (geo p.1 q.1 t, geo p.2 q.2 t) ∈ K
def Sh (r : X → Y) : Prop := LipschitzWith 1 r ∧ ∀ x, nrm (r x) = nrm x
def co (A : Set X) : Set X := {x | ∀ K, IsClosed K → IsClosedUnderAddSmul K → A ⊆ K → x ∈ K}
def Perp (A B : Set X) : Prop := ∀ x ∈ co A, ∀ y ∈ co B, ip x y = 0
def Flat (A : Set X) : Prop := FlatCone (co A)
structure IsometryFamily (X : Type u) [MetricSpace X] [Hadamard X] [HCone X] where
  S : Set (X → X)
  iso : ∀ σ ∈ S, Iso σ
namespace IsometryFamily
def of {ι : Sort*} (σ : ι → X → X) (h : ∀ i, Iso (σ i)) : IsometryFamily X := ⟨range σ, forall_mem_range.2 h⟩
variable (E : IsometryFamily X)
def Fix : Set X := {x | ∀ σ ∈ E.S, σ x = x}
inductive Orb (x : X) : X → Prop
  | refl : Orb x x
  | step {σ y} : σ ∈ E.S → Orb x y → Orb x (σ y)
def orb (x : X) : Set X := {y | E.Orb x y}
def av (x : X) : X := proj E.Fix x
def Free (x : X) : Prop := ∀ m ∈ E.Fix, ip x m ≤ 0
def Pos (x : X) : Prop := ∀ y ∈ E.orb x, 0 ≤ ip x y
def Comm (ρ : X → X) : Prop := ∀ σ ∈ E.S, ∀ x, ρ (σ x) = σ (ρ x)
end IsometryFamily
structure Arr (σ : X → X) (x y : X) : Prop where
  iso : Iso σ
  perp : ip x y = 0
  fix : σ y = y
  sum : σ (x ⊞₂ y) = x ⊞₂ y
structure Rdg {V : Type*} (l : Filter V) (K : Set X) {Z : V → Type w} [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)]
    [∀ v, HCone (Z v)] (r : ∀ v, X → Z v) : Prop where
  closed : IsClosed K
  cn : IsClosedUnderAddSmul K
  sh : ∀ᶠ v in l, Sh (r v)
  iso : ∀ x ∈ K, ∀ y ∈ K, ∀ᶠ v in l, dist (r v x) (r v y) = dist x y
variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

theorem IsClosedConvex.inter (h : IsClosedConvex K) (h' : IsClosedConvex K') : IsClosedConvex (K ∩ K') := ⟨h.1.inter h'.1, h.2.inter h'.2⟩
theorem IsClosedConvex.all {ι : Sort*} {p : ι → X → Prop} (h : ∀ i, IsClosedConvex {x | p i x}) : IsClosedConvex {x | ∀ i, p i x} := by
  rw [setOf_forall]; exact ⟨isClosed_iInter fun i => (h i).1, .iInter fun i => (h i).2⟩
theorem IsClosedConvex.of (h : IsClosed K) (k : IsClosedUnderAddSmul K) : IsClosedConvex K := ⟨h, k.geodesically_convex⟩
theorem closedConvex_setOf_le_inner₂ (κ : X) (a : ℝ) : IsClosedConvex {x | a ≤ ip x κ} := ⟨isClosed_le continuous_const (continuous_coneInner.comp (.prodMk_left κ)), fun x hx y hy t ht => by
  have := gconcave_inner κ x y t ht
  simp only [mem_setOf_eq, coneInner_comm _ κ] at *
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]⟩
theorem cc_ball (z : X) (a : ℝ) : IsClosedConvex {x | dist x z ≤ a} := ⟨isClosed_le (by fun_prop) continuous_const, fun x hx y hy t ht => by
  have := dist_geo_geo x y z z ht
  rw [← geo_unique (x := z) (y := z) (p := z) ht (by simp) (by simp)] at this
  simp only [mem_setOf_eq] at *
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]⟩
theorem cc_eq {f g : X → Y} (h : Iso f) (k : Iso g) : IsClosedConvex {x | f x = g x} := ⟨isClosed_eq h.1.continuous k.1.continuous, geodesicallyConvex_eqLocus h.1 k.1⟩
theorem IsClosedConvex.pre {C : Set Y} (h : IsClosedConvex C) (hK : IsClosedConvex K) (l : LipschitzWith 1 r) (i : ∀ x ∈ K, ∀ y ∈ K, dist (r x) (r y) = dist x y) :
    IsClosedConvex {x | x ∈ K ∧ r x ∈ C} := ⟨hK.1.inter (h.1.preimage l.continuous), fun x hx y hy t ht =>
  ⟨hK.2 x hx.1 y hy.1 t ht, by rw [map_geo l (i x hx.1 y hy.1) ht]; exact h.2 _ hx.2 _ hy.2 t ht⟩⟩
theorem IsClosedConvex.prod {C : Set Y} (h : IsClosedConvex K) (h' : IsClosedConvex C) : CC₂ (K ×ˢ C) := ⟨h.1.prod h'.1, fun _ a _ b t ht => ⟨h.2 _ a.1 _ b.1 t ht, h'.2 _ a.2 _ b.2 t ht⟩⟩
theorem CC₂.inter {P Q : Set (X × Y)} (h : CC₂ P) (h' : CC₂ Q) : CC₂ (P ∩ Q) := ⟨h.1.inter h'.1, fun p a q b t ht => ⟨h.2 p a.1 q b.1 t ht, h'.2 p a.2 q b.2 t ht⟩⟩
theorem cc₂_dist (h : Iso r) (a : ℝ) : CC₂ {p : X × Y | dist (r p.1) p.2 ≤ a} := ⟨isClosed_le ((h.1.continuous.comp continuous_fst).dist continuous_snd) continuous_const, fun p hx q hy t ht => by
  have := dist_geo_geo (r p.1) (r q.1) p.2 q.2 ht
  simp only [mem_setOf_eq, isometry_geo h.1 _ _ ht] at *
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]⟩

theorem least {ι : Sort*} (φ : ι → X → X) (D : ι → Set X) (P : X) (h : ∀ i x, nrm (φ i x) ≤ nrm x) :
    ∃ u, (∀ i, u ∈ D i → φ i u = u) ∧ nrm u ^ 2 ≤ ip u P ∧
      ∀ K, IsClosedConvex K → P ∈ K → (∀ i, ∀ x ∈ K, x ∈ D i → φ i x ∈ K) → u ∈ K := by
  let K₀ : Set X := {x | ∀ K, IsClosedConvex K → P ∈ K → (∀ i, ∀ x ∈ K, x ∈ D i → φ i x ∈ K) → x ∈ K}
  have hF : P ∈ K₀ := fun _ _ h _ => h
  have c : IsClosedConvex K₀ := IsClosedConvex.all fun K => IsClosedConvex.all fun a => IsClosedConvex.all fun _ => IsClosedConvex.all fun _ => a
  have hc : IsClosedConvexNonempty K₀ := ⟨c.1, c.2, P, hF⟩
  obtain ⟨hm, hs⟩ := proj_spec hc (0 : X)
  refine ⟨proj K₀ 0, fun i m => proj_unique hc (fun K a b d => d i _ (hm K a b d) m) ?_, ?_, hm⟩
  · rw [dist_comm 0, dist_comm 0]; exact h i _
  · have := hs P hF
    rw [dist_comm 0, dist_comm 0] at this
    simp only [ip, nrm]; linarith
theorem le_add_sqrt {a m ε : ℝ} (hm : 0 ≤ m) (h : a ^ 2 ≤ a * m + ε) : a ≤ m + √ε := by
  rcases le_total a m with k | k
  · linarith [Real.sqrt_nonneg ε]
  · have : a - m ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith

theorem sh_iso (h : Iso r) : Sh r := ⟨h.1.lipschitz, h.nrm_eq⟩
theorem Sh.comp {Z : Type w} [MetricSpace Z] [Hadamard Z] [HCone Z] {s : Y → Z} (k : Sh s) (h : Sh r) : Sh fun x => s (r x) := ⟨(one_mul (1 : ℝ≥0)) ▸ k.1.comp h.1, fun x => (k.2 _).trans (h.2 x)⟩
theorem Sh.zero (h : Sh r) : r 0 = 0 := nrm_eq_zero.1 ((h.2 0).trans nrm_zero)
theorem eq_of_sq {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * ip x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by rw [dist_sq_eq]; linarith) (sq_nonneg _)))
theorem Sh.smul (h : Sh r) (a : ℝ≥0) (x : X) : r (a • x) = a • r x := eq_of_sq (by
  have := mul_le_mul_of_nonneg_left (inner_le_of_short_map h.1 h.2 (a • x) x) a.2
  rw [coneInner_smul_left, coneInner_self] at this
  rw [coneInner_smul_right, h.2, nrm_smul, nrm_smul, h.2]
  change (a : ℝ) * _ ≤ (a : ℝ) * _ at this
  nlinarith)
theorem Sh.inner_le_inner_map₂ (h : Sh r) (x y : X) : ip x y ≤ ip (r x) (r y) := inner_le_of_short_map h.1 h.2 x y
theorem Sh.F2 (h : Sh r) (x y : X) : dist (r (x ⊞₂ y)) (r x ⊞₂ r y) ^ 2 ≤ 2 * ip (r x) (r y) - 2 * ip x y := by
  have a := coneInner_box_superadditive (r (x ⊞₂ y)) (r x) (r y)
  have b := h.inner_le_inner_map₂ (x ⊞₂ y) x
  have c := h.inner_le_inner_map₂ (x ⊞₂ y) y
  have d := coneInner_box_superadditive x x y
  have e := coneInner_box_superadditive y x y
  rw [coneInner_self, coneInner_comm _ (_ ⊞₂ _)] at d e
  rw [dist_sq_eq, h.2, nrm_box_sq, nrm_box_sq, h.2, h.2]
  linarith [coneInner_comm x y]
theorem Sh.box (h : Sh r) (e : ip (r x) (r y) ≤ ip x y) : r (x ⊞₂ y) = r x ⊞₂ r y := dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [h.F2 x y]) (sq_nonneg _)))
theorem Sh.isoOn (h : Sh r) (i : ∀ x ∈ K, ∀ y ∈ K, dist (r x) (r y) = dist x y) : IsoOn K r := ⟨fun c x _ => h.smul c x, fun x a y b => ⟨i x a y b, map_box h.1 h.smul (i x a y b)⟩⟩
theorem eq_of_le (h : nrm x ^ 2 ≤ ip x y) (h' : nrm y ≤ nrm x) : x = y := eq_of_sq (by linarith [pow_le_pow_left₀ (nrm_nonneg _) h' 2])
theorem inner_box_self₄ (x y : X) : ip x (x ⊞₂ y) = nrm x ^ 2 + ip x y := by
  rw [ip, dist_box_self, nrm_box_sq]; ring
theorem exists_lim (hK : IsClosed K) {s : ℕ → X} (m : ∀ J, s J ∈ K) (l : LipschitzWith 1 r)
    (i : ∀ J J', dist (r (s J)) (r (s J')) = dist (s J) (s J')) {k : Y} (t : Tendsto (fun J => dist (r (s J)) k) atTop (𝓝 0)) :
    ∃ x ∈ K, Tendsto s atTop (𝓝 x) ∧ r x = k := by
  have : CauchySeq s := Metric.cauchySeq_iff.2 fun ε e =>
    (Metric.cauchySeq_iff.1 (tendsto_iff_dist_tendsto_zero.2 t).cauchySeq ε e).imp fun N a m b n c => i m n ▸ a m b n c
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete this
  exact ⟨x, hK.mem_of_tendsto hx (.of_forall m), hx,
    tendsto_nhds_unique ((l.continuous.tendsto x).comp hx) (tendsto_iff_dist_tendsto_zero.2 t)⟩

end HadamardCones
