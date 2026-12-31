import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.ModulusBound
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.NearNullDecomposition
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.FibreTransport
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.BoundaryDecomposition
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingOperators
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingOperators
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.Lines

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Prime
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Tests.Cox (ob)
open Period.Local (euler)
open FormsAsCovers.Summit.Boundary (Scale)
open Hecke (sized supportFrameCostConst)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : (convex P).Convex} {U V Z u : P → ℝ} {k : List (Exact.Class P × (P → ℝ))}
  {l L : List (P → ℝ)} {Φ : Operator P} {a c x y : ℝ}

variable (d V k l) in
def exact (H : (convex P).Convex) : Test H := .proj 0 ∘ₗ derive H (Cox.const d 0) (points l) ∘ₗ lifts V d H k

variable (d U V Z k l Φ) in
structure IsStrict : Prop where
  lifts : Lifts V Z d k Φ
  div : {U, V} ⊆ ((whole P).Div : Set (P → ℝ))
  nonneg : 0 ≤ Z
  le : U ≤ Z
  unit : ∀ υ ∈ k.map (·.2) ++ l, υ ∈ units P
  lt : ∀ x ∈ k, ∀ p, 0 < U p → x.2 p ≤ V p

theorem IsStrict.value (h : IsStrict d U V Z k l Φ) : ∀ᶠ H in polars P, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄, (theory H Y).LiesOn U (ob E) →
    value (exact d V k l H) E = (theory H Y).op (points (k.map (·.2) ++ l)) (Φ _ euler) (ob E) := by
  have chow : points l * (k.map fun x => .X (Exact.point V x.2)).prod - points (k.map (·.2) ++ l) ∈ (whole P).null U := toChow_eq.1 <| by
    simp only [points, List.map_append, List.prod_append, map_mul, map_list_prod, List.map_map]
    refine (mul_comm ..).trans (congrArg (List.prod · * _) (List.map_congr_left fun x i => ?_))
    have unit := h.unit _ (List.mem_append_left l (List.mem_map_of_mem i))
    exact cls_congr (fun p q => by simp [Exact.point, h.lt x i p q]) (Exact.point_div (h.div (by simp)) unit) (unit_div unit)
  filter_upwards [Hecke.polars_true X (h.lifts.2.and (h.lifts.1.bound.and (h.lifts.1.act.and (eventually_theories_of_rich (eventually_null chow (h.div (by simp)))))))] with H all Y E on
  obtain ⟨lift, ⟨_, bound⟩, act, null⟩ := all Y
  have test : (theory H Y).IsTest (fun _ => True) 1 euler := (Y.all.cox H).isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.regular H) _
  have div := div_theory H Y
  obtain ⟨t, -, e⟩ := exists_lifts (V := V) (isTrue_theory H Y) div test.1 k
  have sub {M} (m : (theory H Y).LiesOn U M) : (theory H Y).LiesOn Z M := m.mono fun p _ => h.le p
  have := null ((bound (test.mono (by simp))).mono fun _ => sub) on
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul] at this
  rw [← this, Transport.value, show E.obj.chi = Near.hilbertOf H (T := theory H Y) euler (ob E) from chi_eq_euler H Y E, exact, LinearMap.comp_apply, LinearMap.comp_apply, e]
  refine ((congrFun (derive_eq div _ t (ob E)) 0).trans (congrArg _ ((theory H Y).twist_zero _))).trans ((thick_liesOn Z).act_congr (fun M m => ?_) _ (sub on))
  refine .trans ?_ ((lift div test.1 (test.mono (by simp)) M m).trans (act (test.mono (by simp)) _ M m))
  rw [e]; exact congrArg t ((theory H Y).twist_zero _).symm

theorem points_floor {T : Sheaves P} {t M} (test : T.IsTest (T.LiesOn Z) a t) (div : ∀ υ ∈ L, υ ⊔ 0 ∈ T.Div) (on : T.LiesOn Z M) (pos : 0 < c) (two : 2 ≤ x / c) :
    |x ^ L.length * T.op (points L) t M| ≤ (2 * c) ^ L.length * |T.op (Hecke.points ⌊x / c⌋₊ L) t M| := by
  have x0 : 0 < x := (div_pos_iff_of_pos_right pos).1 (by linarith)
  rw [Hecke.points_mul test div on, show Hecke.points 1 L = points L by simp [Hecke.points, points], abs_mul, abs_mul, abs_pow, abs_pow, ← mul_assoc, ← mul_pow,
    abs_of_pos x0, Nat.abs_cast]
  gcongr; linarith [(div_le_iff₀ pos).1 (show x / c ≤ 2 * ⌊x / c⌋₊ by linarith [Nat.lt_floor_add_one (x / c)])]

variable (d) in
def dominatedPointCostConstant : ℝ := 2 * 2 ^ (price_exists_degreeNormBound_eq_pow (Cox.const d 0)).choose

theorem dominatedPointCostConstant_pos : 0 < dominatedPointCostConstant d := by unfold dominatedPointCostConstant; positivity

theorem dominates_floor (S : Scale X) (pos : 0 < c) (dom : (convex P).Dominates (c • S.B.1) u) (i) :
    (convex P).Dominates (S.N i • S.B.1) ((⌊S.N i / c⌋₊ : ℝ) • u) := by
  have rest := (convex P).Convex.smul_mem (sub_nonneg.2 ((le_div_iff₀ pos).1 (Nat.floor_le (div_pos (S.pos i) pos).le))) S.B.2
  exact ⟨Set.mem_of_eq_of_mem (by module) (add_mem rest ((convex P).Convex.smul_mem (⌊S.N i / c⌋₊).cast_nonneg dom.1)),
    Set.mem_of_eq_of_mem (by module) (add_mem rest ((convex P).Convex.smul_mem (⌊S.N i / c⌋₊).cast_nonneg dom.2))⟩

theorem points_le (S : Scale X) (y0 : 0 < y) (ample : IsConvex (S.U.1 - y • S.H.1)) (pos : 0 < c) (dom : ∀ υ ∈ L, (convex P).Dominates (c • S.B.1) (υ ⊔ 0)) {i} (two : 2 ≤ S.N i / c) {Y : X.Over} {t} {E : Y.Cx S.H}
    (test : (theory S.H Y).IsTest ((theory S.H Y).LiesOn Z) a t) (on : (theory S.H Y).LiesOn Z (ob E)) :
    |S.N i ^ L.length * (theory S.H Y).op (points L) t (ob E)| ≤ (dominatedPointCostConstant d * c) ^ L.length * (a * cost d y⁻¹) * size (S.fits.family.h i) E := by
  have mem υ m : υ ⊔ 0 ∈ Deg S.H := deg_le S.mem ⟨c, dom υ m⟩
  have am : IsAmple (Y.all.rich S.H) (S.fits.family.h i) := S.fits.family.ample i
  have wide : (sized am).IsTest ((sized am).LiesOn Z) (a * cost d y⁻¹) t := ⟨test.1, mul_nonneg test.2 (Transport.cost_twist_constant_pos ..).le, fun m => (test.le m).trans <|
    (mul_le_mul_of_nonneg_left ((size_polar _).ge.trans (size_le (K := y⁻¹) am.nef (.of_nef (g := polar S.H) S.H.2
      (((ample.add (IsConvex.const_mul S.B.2 (S.pos i).le)).const_mul (inv_pos.2 y0).le).congr fun _ => by simp [polar]; field_simp; ring)) _)) test.2).trans (mul_assoc ..).ge⟩
  have all l (sub : l ⊆ L) : (sized am).IsTest ((sized am).LiesOn Z) ((sized am).price 1 ^ l.length * (a * cost d y⁻¹)) ((sized am).op (Hecke.points ⌊S.N i / c⌋₊ l) t) := by
    induction l with
    | nil => rwa [Hecke.points, List.map_nil, List.prod_nil, map_one, List.length_nil, pow_zero, one_mul]
    | cons υ l old =>
      obtain ⟨m, rest⟩ := List.cons_subset.1 sub
      have k := (dominates_floor S pos (dom υ m) i).mono (H' := (1 : ℝ) • (S.U.1 + S.N i • S.B.1)) (by simp)
      rw [Hecke.points, List.map_cons, List.prod_cons, op_mul, List.length_cons, pow_succ', mul_assoc]
      exact (thick_liesOn Z).isTest_X (old rest) le_rfl (Hecke.sized_dom (g := (⌊S.N i / c⌋₊ : ℝ) • ⟨_, mem υ m⟩) am ⟨k.1, k.2⟩)
  have := (all L (.refl _)).le (M := ob E) on
  rw [(price_exists_degreeNormBound_eq_pow (Cox.const d 0)).choose_spec (sized am) rfl] at this
  exact (points_floor test (fun υ m => (div_theory S.H Y).ge (mem υ m)) on pos two).trans ((mul_le_mul_of_nonneg_left this (by positivity)).trans_eq
    (by rw [show (sized am).mass (ob E) = size (S.fits.family.h i) E from Hecke.size_out]; simp only [dominatedPointCostConstant, mul_pow, mul_one]; ring))

variable (X) in
theorem IsStrict.on (h : IsStrict d U V Z k l Φ) : letI L := k.map (·.2) ++ l; ∀ᶠ H in polars P, ∀ ⦃S : Scale X⦄, S.H = H → U ∈ S.base → ∀ y > (0 : ℝ), IsConvex (S.U.1 - y • S.H.1) → ∀ c > (0 : ℝ),
    (∀ υ ∈ L, (convex P).Dominates (c • S.B.1) (υ ⊔ 0)) → ∀ ⦃b : Deg S.H⦄, b.1 ∈ Deg S.B → ∀ ⦃D : S.I → _⦄ ⦃a⦄ ⦃t : ∀ Y : X.Over, _⦄ ⦃Q : Deg S.H → ∀ ⦃Y : X.Over⦄, Y.Cx S.H → Prop⦄,
    (∀ Y, (theory S.H Y).IsTest ((theory S.H Y).LiesOn Z) a (t Y)) → (∀ i ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, IsFine (D i) (S.fits.family.h i) E → Q (S.fits.family.h i) E) →
    (Hecke.Always X b y fun N h Y _ E ε => Q h E → (theory S.H Y).Kills (N • Z) (ob E) → |(theory S.H Y).op (Hecke.points N L) (Φ _ euler - t Y) (ob E)| ≤ ε) →
      S.fits.family.HasDeepNormOnLayer (fun i => S.N i ^ L.length • exact d V k l S.H) D U ((dominatedPointCostConstant d * c) ^ L.length * (a * cost d y⁻¹)) := by
  filter_upwards [h.value (X := X), Hecke.polars_true X h.lifts.1.bound]
  generalize k.map (·.2) ++ l = L
  rintro _ value bound S rfl mem y y0 ample c c0 lines b under D a t Q near cond null
  obtain ⟨r, above⟩ := Submodule.smul_mem _ y under
  let F := S.fits.family
  have r0 : 0 < |r| + 1 := by positivity
  replace above := above.mono (H' := (|r| + 1) • S.B.1) (by rw [← sub_smul]; exact (convex P).Convex.smul_mem (by linarith [le_abs_self r]) S.B.2)
  have cost := Hecke.one_le_supportFrameCostConst d
  obtain ⟨x, ⟨x0, dom⟩, -, thin⟩ := ((F.eventually_dom (S.posPart mem) (show 0 < (20 * supportFrameCostConst d)⁻¹ by positivity)).and
    (Ioc_mem_nhdsGT (show 0 < (|r| + 1)⁻¹ / 2 by positivity))).exists
  refine ⟨x, x0, deep_mono (deep_of_modulus (l := atTop.comap S.N) (.of_forall fun i => (F.ample i).nef) 
    (mul_nonneg (pow_pos (mul_pos dominatedPointCostConstant_pos c0) _).le (mul_nonneg (near X.self).2 (Transport.cost_twist_constant_pos ..).le))
    fun ω lim ε z => ?_) S.lim.le_comap⟩
  have top {c : ℝ} (p : 0 < c) := (tendsto_comap (f := S.N) (x := atTop)).atTop_div_const p
  filter_upwards [(top c0).eventually_ge_atTop 2, (top r0).eventually_ge_atTop 2,
    (tendsto_nat_floor_atTop.comp (top r0)).eventually (null lim (ε / (2 * (|r| + 1)) ^ L.length) (by positivity))] with i first second null Y E m fine has
  obtain ⟨σ, rounds⟩ := Hecke.frames.2 S.large (F.ample i) Y
  have N0 := S.pos i
  have pos : 0 ≤ (dom.deg i).1 := smul_nonneg N0.le (smul_nonneg x0.le (posPart_nonneg _))
  have kills : (theory S.H Y).Kills ((S.N i * x) • U⁺) (ob E) := mul_smul (S.N i) x U⁺ ▸
    ((Y.all.cox S.H).killed_ord pos).2 (Hecke.Small.killed (dom.dom i) (F.ample i) pos (fine.fewer (Set.singleton_subset_iff.2 (.inl rfl))))
  have on : (theory S.H Y).LiesOn U (ob E) := kills.liesOn.of_smul.mono fun p q => (posPart_eq_self.2 (posPart_pos_iff.1 (show 0 < (U p)⁺ from q)).le).le
  have sub := on.mono fun p _ => h.le p
  have small := null (h := F.h i) ⟨(ample.add (dominates_floor S r0 above i).2).congr fun _ => by simp [F, polar]; ring⟩ rounds (Hecke.fine_empty fine) has
    (cond i (fine.fewer (Set.subset_insert ..))) ((theory S.H Y).kills_mono kills fun p _ => by
      rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]
      refine mul_le_mul ?_ (sup_le (h.le p) (h.nonneg p)) (posPart_nonneg U p) (Nat.cast_nonneg _)
      have := Nat.lt_floor_add_one (S.N i / (|r| + 1))
      simp only [Function.comp_apply, div_eq_mul_inv] at *; linarith [mul_le_mul_of_nonneg_left thin N0.le])
  have test := ((bound Y).choose_spec ((Y.all.cox S.H).isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.regular S.H) _)).add ((near Y).smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at test
  change |S.N i ^ L.length * Transport.value (exact d V k l S.H) E| ≤ _
  rw [value on, ← add_sub_cancel (t Y) (Φ (theory S.H Y) euler), map_add, Pi.add_apply, mul_add]
  exact (abs_add_le ..).trans (add_le_add (points_le S y0 ample c0 lines first (near Y) sub) ((points_floor test (fun υ m => (div_theory S.H Y).ge (deg_le S.mem ⟨c, lines υ m⟩))
    sub r0 second).trans ((mul_le_mul_of_nonneg_left small (by positivity)).trans_eq (by field_simp))))

variable (h : IsStrict d U V Z k l Φ)
include h

end FormsAsCovers.Summit.Far.Prime
