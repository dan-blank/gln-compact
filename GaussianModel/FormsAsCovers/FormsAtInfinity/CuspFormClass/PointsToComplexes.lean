import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.GreenForm
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Defs

namespace FormsAsCovers.Infinity.True

open Tests Space Sheaves Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open Near (DeepNorm KilledByDominatedDivisor IsBand NormOn)
open MvPolynomial (X)

variable {P : Type} {Y : Space P} {m l q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D : P → ℝ} {U : Ultrafilter P} {π : Patches P} {K R S : ℝ} {g h : F.coords}
  {Φ : Ultrafilter P → ℝ → List (Term F (m + 1)) → Prop}

theorem sized_mono (s : Sized g R) (l : R ≤ S) : Sized g S :=
  ⟨s.1.trans_le l, fun p => (s.2 p).trans l, s.3.mono l, s.4.mono (pow_le_pow_left₀ s.1.le l 2)⟩

theorem poly_congr {L} (e : F.z * g.1 =ᶠ[L] F.z * h.1) (G : List (Term F m)) : F.cls L (poly g G) = F.cls L (poly h G) := by
  simp only [cls_poly]; congr 2; ext a; congr 1
  exact Near.Arch.cls_congr (by simpa only [Subalgebra.coe_mul, ← mul_assoc] using! e.mul (.refl _ a.f.1)) (g * a.f).2.one (h * a.f).2.one

variable (q F Z τ V W D π K) in
structure Sound : Prop extends Rapid q F π where
  band : IsBand Y F.z W
  div : τ ∈ Y.Div ∧ V ∈ Y.Div
  depth : V ≤ W ∧ W ≤ τ
  nonneg : 0 ≤ D
  le : D ≤ (V - F.z) ⊔ 0
  tame : D ∈ F.Tame
  weight (i : ℕ) (p : P) : |π.w i p| ≤ 1
  edge (i : ℕ) : π.G i ∈ Y.Div ∧ π.G i ≤ π.e i
  size (i : ℕ) : 1 ≤ π.r i ∧ π.r i ≤ (i + 2) ^ q ∧ F.Dom (π.r i) (π.w i * (D ⊓ π.e i))
  cutoff (l : ℕ) : ∃ g : F.coords, F.z * g.1 = trim F.z W D l ∧ OnBase Z g ((l + 2) ^ q) ∧
    ∀ i : ℕ, Bounded F (X (π.w i * (F.z * g.1 ⊓ π.e i))) ((i + 2) ^ q * (l + 2) ^ q)
  patch (i : ℕ) : ∀ᶠ T in F.theories, ∀ s, ∀ t ≥ s, IsLong F τ W D Empty.elim K T s →
    DeepNorm T F.z W (fun M => T.LiesOn F.z M ∧ KilledByDominatedDivisor T 1 (π.G i) M) (π.Θ i) t → DeepNorm T F.z W (fun M => T.LiesOn F.z M ∧ T.LiesOn W M) (π.cycle D i) t →
      DeepNorm T F.z W (T.LiesOn W) (π.cycle D i) ((i + 2) ^ q * t)

variable (F V W D Φ) in
def IsShallow (l : ℕ) (ζ : Tests.Poly P) : Prop := ∀ k ≤ l, ∀ U, Level F W k U → (∀ᶠ p in U, F.z p ≤ 2 * V p) →
  ∃ G, Φ U (1 / (l + 2)) G ∧ ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) ζ = F.cls (F.near F.z U) (poly d G)

noncomputable def vertical (z : P → ℝ) : Ideal (Tests.Poly P) := .span (X '' {v | ∀ p, z p = 0 → v p = 0})

variable (m D π) in
def IsPlain (z : P → ℝ) (ζ : ℕ → Tests.Poly P) : Prop :=
  ∀ j, ((∀ i, (π.Θ i).IsHomogeneous m) → (ζ j).IsHomogeneous (1 + m)) ∧ ∃ I ≥ j, ζ j - π.upto D I ∈ vertical z

theorem isHomogeneous_upto (h : ∀ i, (π.Θ i).IsHomogeneous m) (D I) : (π.upto D I).IsHomogeneous (1 + m) :=
  .sum _ _ _ fun i _ => (MvPolynomial.homogeneousSubmodule _ ℝ _).smul_mem _ ((MvPolynomial.isHomogeneous_X ℝ _).mul (h i))

theorem plain_correction (g : F.coords) (G : List (Term F m)) (pos : ∀ i, 0 ≤ π.e i) (I) : letI ζ := poly g G - π.upto (F.z * g.1) I
    ((∀ i, (π.Θ i).IsHomogeneous m) → ζ.IsHomogeneous (1 + m)) ∧ ζ ∈ vertical F.z :=
  ⟨fun h => .sub ((MvPolynomial.homogeneousSubmodule _ ℝ (1 + m)).list_sum_mem (List.forall_mem_map.2 fun a _ => (MvPolynomial.isHomogeneous_X ℝ _).mul
    (by simpa using MvPolynomial.IsHomogeneous.prod univ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℝ (a.u i).1))) (isHomogeneous_upto h _ _),
    sub_mem (list_sum_mem (List.forall_mem_map.2 fun _ _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, by simp +contextual, rfl⟩)))
      (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, fun p z => by simp [z, show 0 ≤ π.e i p from pos i p], rfl⟩)))⟩

variable (F Z W D π) in
structure IsStep (B : ℝ) (l : ℕ) (ζ : Tests.Poly P) : Prop where
  far (N : ℕ) (U : Ultrafilter P) : (∀ᶠ p in U, l * F.z p < W p) → ‖(long N F Z).cls (F.near F.z U) ζ‖ ≤ B / (l + 2)
  rest (N : ℕ) (U : Ultrafilter P) {k : ℕ} : k ≤ l → Level F W k U → ∃ Q ∈ F.polys, ‖F.cls (F.near F.z U) Q‖ ≤ B ∧
    ‖(long N F Z).cls (F.near F.z U) (ζ + π.upto D (2 * l + 5) - X D * Q)‖ ≤ B / (k + 2) * (1 / (N + 1) + 1 / (l + 2))

variable (F Z W D π) in
def Steps (ζ : ℕ → Tests.Poly P) : Prop :=
  ∃ B > 0, ∀ j, ∃ l ≥ j, ∃ ξ ∈ F.polys, ζ j = ξ + π.upto D (2 * l + 5) ∧ ξ ∈ shallow Y F.z W (2 * l + 4) ∧ IsStep F Z W D π B l ξ

namespace Sound

variable (s : Sound q F Z τ V W D π K)
include s

theorem tidy : Tidy F τ W D Empty.elim π fun i => (i + 2) ^ q :=
  ⟨s.band.dW, s.depth.2, s.nonneg, s.le.trans (sup_le_sup_right ((sub_le_self _ F.nonneg).trans s.depth.1) _), s.tame, nofun, s.weight, fun i => ⟨s.tube i, (s.edge i).2⟩,
    (s.size · |>.1), (s.size · |>.2.1), (s.size · |>.2.2), s.bounded,
    (s.summable (q + q)).of_nonneg_of_le (fun i => by have := (s.size i).1; positivity) fun i => by grw [(s.size i).2.1, pow_add]⟩

theorem tidy_long (N) : Tidy (long N F Z) τ W D Empty.elim π fun i => (i + 2) ^ q :=
  { s.tidy with tame := tame_long s.tame, base := nofun, dom := fun i => dom_long (s.size i).2.2 (s.tidy.pos i).le, bounded := fun i => bounded_long (s.bounded i) }

theorem inside_or (U : Ultrafilter P) : (∀ᶠ p in U, F.z p ≤ 2 * V p) ∨ D =ᶠ[F.near F.z U] 0 := (U.em _).imp_right fun h => by
  have := s.band.dz; have := s.div.2
  exact (near_of (E := (2 : ℝ) • (F.z - V)) (by divisor) (h.mono fun p h => by dsimp; linarith)).mono fun p h =>
    le_antisymm ((s.le p).trans (max_le (by dsimp at h ⊢; linarith) le_rfl)) (s.nonneg p)

theorem cycle_zero {v i L} (e : v =ᶠ[L] 0) (t : π.w i * (v ⊓ π.e i) ∈ F.Tame) : F.cls L (π.cycle v i) = 0 := by
  rw [Patches.cycle, map_mul, Near.Arch.cls_zero (e.mono fun p e => by simp [e, show 0 ≤ π.e i p from s.tube i p]) t, zero_mul]

theorem sloped {v} (pos : 0 ≤ v) (le : v ≤ W ⊔ 0) (t : ∀ i, π.w i * (v ⊓ π.e i) ∈ F.Tame) {N} (total : ∑ i ∈ range N, |π.c i| * (i + 2) ^ q ≤ S) :
    Sloped F K (W ⊔ 0) (π.upto v N) S :=
  (Sloped.sum (fun i => ((s.bounded i).sloped le_sup_right (tame_div (t i)) one_pos fun p => by
    grw [Pi.mul_apply, abs_mul, s.weight, abs_of_nonneg (le_inf pos (s.tube i) p), ← le p]; simp).smul (π.c i)) _).mono (by simpa)

variable (pt : Pointwise m F Z τ V W π Φ)
include pt

theorem based_decay (i r : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ U, Level F W l U → Based F U (fun _ : Unit => D) (π.cycle D i) ((i + 2) ^ q) (1 / (l + 2) ^ r) := by
  obtain ⟨B, -, green⟩ := pt.green (2 * q + r)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B, eventually_gt_atTop i] with l late lt U level
  obtain off | inV := (s.inside_or U).symm
  · exact based_of_norm (by positivity) (by rw [s.cycle_zero off (s.tidy.tame_patch i), norm_zero]; positivity)
  obtain ⟨G, green⟩ := green (l + 1) 1 one_pos
  obtain ⟨t, one, tight, -⟩ := (green l l.lt_succ_self U level inV).1.close late
  obtain ⟨g, eq, base, dom⟩ := s.cutoff l
  have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
  refine ⟨fun _ => t i • π.Θ i, fun _ => ⟨F.polys.smul_mem (s.bounded i).mem _, by grw [map_smul, norm_smul, Real.norm_eq_abs, one, (s.bounded i).cls, one_mul]⟩, ?_⟩
  refine (congrArg _ ?_).trans_le ((tight i lt (R := (l + 2) ^ q * (l + 2) ^ q) (sized_mono base.1 (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [l.cast_nonneg (α := ℝ)]))))
    (eq ▸ s.tidy.trim_nonneg l) (eq.trans_le (inf_le_left.trans s.tidy.le)) ((dom i).mono (by gcongr))).trans
      (le_of_eq (by field_simp; ring)))
  simp only [Fintype.sum_unique, map_sub, Patches.cycle, map_mul (F.cls _), map_smul, mul_smul_comm, ← co_apply, Near.Arch.cls_congr near g.2.one s.tame,
    Near.Arch.cls_congr (EventuallyEq.rfl.mul (near.inf .rfl)) (MvPolynomial.X_mem_supported.1 (dom i).mem) (s.tidy.tame_patch i)]

theorem based_cycle (i) {ε} (pε : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ U, Level F W l U → Based F U (fun _ : Unit => D) (π.cycle D i) ((i + 2) ^ q) ε :=
  ((s.based_decay pt i 1).and (eventually_inv pε)).mono fun _ h U level => (h.1 U level).mono le_rfl h.2

theorem deepNorm (i : ℕ) : ∀ᶠ T in F.theories, ∀ s, IsLong F τ W D Empty.elim K T s →
    DeepNorm T F.z W (T.LiesOn W) (π.cycle D i) ((i + 2) ^ (q + q) * (|K| * (2 * fee F + 2)) * s) := by
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  have late {Q : ℕ → Sheaves P → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ T in F.theories, Q l T) : ∀ᶠ T in F.theories, ∀ᶠ l in atTop, Q l T :=
    (eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (id (α := ∀ᶠ T in F.theories, Q l T))).mono fun _ => h.mono
  have deep {Q : Ultrafilter P → Prop} (h : ∀ᶠ l in atTop, ∀ U, IsFinite F τ U → Level F W l U → Q U) :
      ∀ᶠ l : ℕ in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) → Q U := (eventually_forall_ge_atTop.2 h).mono fun l h U fin on =>
    let ⟨_, top⟩ := fin.2; let ⟨k, le, _, level⟩ := exists_level (F := F) (W := W) ((on.and top).mono fun p h => ⟨sub_pos.1 h.1, (s.depth.2 p).trans h.2.le⟩); h k le U fin level
  have h := s.band; have dG := (s.edge i).1
  filter_upwards [eventually_countable_forall.2 fun j => late ((deep (pt.edge i _ (pos j))).mono fun l x =>
      (normOn_of_based (K := K) (u := Empty.elim) (s.bounded i).mem nofun (concave_deep h l) (inf_div dG (h.deep l)) s.div.1 le_rfl (pos j)
        fun U f d => based_of_norm le_rfl (x U f (d.mono fun _ q => (lt_min_iff.1 q).2) (d.mono fun _ q => (lt_min_iff.1 q).1))).and (F.rich (eventually_inf dG (h.deep l)))),
    eventually_countable_forall.2 fun j => late ((deep ((s.based_cycle pt i (pos j)).mono fun _ h U _ => h U)).mono fun l =>
      normOn_of_based (K := K) (s.tidy.bounded_cycle i).mem (fun _ => s.tame) (concave_deep h l) (h.deep l) s.div.1 (s.bounded i).nonneg (pos j)), s.patch i]
    with T edge cycle patch t long
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt long.pos
  have one := long.rules.one_le; have := long.pos; have := local_to_sheaf_const_pos F
  have big : (1 : ℝ) ≤ (i + 2) ^ q := one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
  have le : K * (2 * t) ≤ K * (t * fee F * ((i + 2) ^ q + 1) + 2 * t) := by gcongr _ * ?_; exact le_add_of_nonneg_left (by positivity)
  refine (patch t _ (le.trans' (by nlinarith)) long ((edge j).mono fun l x c χ test M on => (x.1 long.shallow t long.pos nofun).mono (le.trans' (by grw [lt]; simp)) test
      ⟨on.1.1, on.2, fun N i => x.2 N (on.1.2.inherits i).liesOn⟩)
    ((cycle j).mono fun l x c χ test M on => (x long.shallow t long.pos fun _ => long.point).mono (by grw [lt]; simp) test ⟨on.1.1, on.2, fun _ _ => id⟩)).mono ?_
  rw [pow_add, mul_assoc _ _ t, mul_assoc (_ ^ q), abs_of_pos (one_pos.trans_le one)]; gcongr _ * ?_
  linarith [le_mul_of_one_le_left (show 0 ≤ K * t * (fee F + 2) by positivity) big]

end Sound

variable (F) in
abbrev wider : Setup Y := { F with R := F.R + 1, one_le := F.one_le.trans (lt_add_one _).le }

end FormsAsCovers.Infinity.True
