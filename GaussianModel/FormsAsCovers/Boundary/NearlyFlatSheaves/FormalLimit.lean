import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.Pigeonhole
import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.Convergence
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.TelescopeCone
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.CokernelStep
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.LimitTransfer
import GaussianModel.FormsAsCovers.Bounds.BandSheaves.MeanRank

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Tower Filter Topology
open RamanujanBound.Descent (cone ext_cone)
open Big (on)
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {y z a Y k : Form 𝒜} {g : G}

section
variable {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)}

theorem mass_res_mono (f : IsFlat σ a.g) (k : IsFlat σ z.g) (d : a ∣ z) (X) : σ.mass (res a X) ≤ σ.mass (res z X) := by
  obtain ⟨b, rfl⟩ := d
  obtain ⟨e, h⟩ := exists_times_mul a b X.obj
  obtain ⟨g, eq⟩ : ∃ g, mulBy a X ≫ g = mulBy (a * b) X := ⟨ObjectProperty.homMk _, ObjectProperty.hom_ext _ (h.trans (Category.assoc ..)).symm⟩
  have := Bound.Layers.mrank_comp_le_left σ (mulBy a X) g
  rw [eq,
    Bound.Layers.mrank_eq σ (tri_res ..), Bound.Layers.mrank_eq σ (tri_res ..), f.mass, k.mass] at this
  linarith

end

variable [NeZero r] [Module ℝ G] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

def Level (y : Form 𝒜) : Prop := y.g ∈ K.nef ∧ -y.g ∈ K.nef

omit [NeZero r] in
variable {K} in
theorem Level.mul (h : Level K y) (k : Level K z) : Level K (y * z) := ⟨add_mem h.1 k.1, by simpa using add_mem k.2 h.2⟩

omit [NeZero r] in
variable {K} in
theorem Level.pow (h : Level K y) (n : ℕ) : Level K (y ^ n) := ⟨by simpa using nsmul_mem h.1 n, by simpa using nsmul_mem h.2 n⟩

def Stable (𝔸 : Axes 𝒜 r) (v : Form 𝒜) : Prop := ∀ (R : Type) [Ring R] [BigLength R] (σ : Stability (𝔸.Mod R)), IsMild σ → Respects σ v ∅

theorem test_twist {T : Sheaves P} {u c χ} (t : T.IsTest (fun _ => True) c χ) (a : u ∈ T.Nef) (b : -u ∈ T.Nef) (M) : χ (T.twist u M) = χ M := by
  have d := Sheaves.mem_div a
  let f (j k : ℕ) := T.act ((1 - T.shift u) ^ j) χ (T.twist (k • u) M)
  have step (j k) : f (j + 1) k = f j k - f j (k + 1) := by
    simp only [f]
    rw [pow_succ', map_mul, succ_nsmul', T.twist_add d (nsmul_mem d k), Module.End.mul_apply, map_sub, map_one]
    exact congrArg (_ - ·) (Sheaves.act_shift d)
  have down (j) (z : ∀ k, f (j + 1) k = 0) : f 1 0 = 0 := by
    induction j with
    | zero => exact z 0
    | succ j ih =>
      have lin (k : ℕ) : f (j + 1) k = f (j + 1) 0 ∧ k * f (j + 1) 0 = f j 0 - f j k := by
        induction k with
        | zero => simp
        | succ k h => push_cast; constructor <;> linarith [z k, step (j + 1) k, step j k, h.1, h.2]
      obtain ⟨c, t⟩ := Sheaves.thick_top.exists_act t ((1 - T.shift u) ^ j)
      refine ih fun k => (lin k).1.trans (eq_zero_of_bounded (b := |f j 0| + c * (T.cost 1 * T.mass M)) fun k => ?_)
      exact (lin k).2 ▸ (abs_sub ..).trans (add_le_add_right ((t.le trivial).trans (mul_le_mul_of_nonneg_left (T.mass_twist le_rfl
        (by simpa only [one_smul] using add_mem T.nef (nsmul_mem a k)) (by simpa only [one_smul, smul_neg, sub_eq_add_neg] using add_mem T.nef (nsmul_mem b k)) rfl) t.nonneg)) _)
  simpa [f, T.twist_zero] using (sub_eq_zero.1 ((step 0 0).symm.trans (down (2 * T.C) fun k =>
    Sheaves.thick_top.act_triv (Ideal.pow_mem_of_pow_mem _ (Sheaves.pow_mem_triv _) (Nat.le_succ _)) t.1 trivial))).symm

include reg in
theorem exists_scale (g : G) : ∃ s : Scale r, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (𝔸.Mod R),
    Standard s σ ∧ IsMild σ ∧ (∀ {b}, g - b ∈ K.nef → Slight σ 1 b) ∧ ∀ {y}, Level K y → IsFlat σ y.g := by
  have := fineAxes K.toAmple reg
  obtain ⟨v, ex⟩ := eventually_standard 𝔸 {g, -𝔸.h}
  obtain ⟨s, ε, large⟩ : ∃ s : Scale r, s.ε = 1 / 10 ∧ v ≤ s.v := ⟨⟨1 / 10, by simp, le_rfl, 0, v⟩, rfl, le_rfl⟩
  refine ⟨s, fun R _ _ _ => (ex s large R).imp fun σ ⟨st, turn⟩ => ?_⟩
  have := two_le_pi
  have m : IsMild σ := (turn _ (by simp)).below.mono
  refine ⟨st, m, fun {b} n _ _ _ a => ((lowers_of_raises (g := b - g) (ε := 0) (fun _ _ x => (K.toAmple.below m (by simpa) x).mono)
    ((turn g (by simp)).above a)).of_iso (twAdd _ (by simp))).mono, fun {y} f => ⟨K.toAmple.below m f.1,
    fun a => (lowers_of_raises (ε := 0) (fun _ _ b => (K.toAmple.below m f.2 b).mono) a).mono, fun θ X => ?_⟩⟩
  have e (X) := (σ.proj_additive θ).iso (Cox.outIso X)
  rw [← e, ← e X, ← Cox.twist_isoClass, ← K.deg_ord y.g]
  exact test_twist (T := K.sheaves reg R) (u := K.ord y.g) (χ := fun M => σ.proj θ (Cox.IsomorphismClass.out M))
    ⟨fun _ _ _ t _ _ _ => σ.proj_additive θ t, zero_le_one.trans s.one_le_C, fun _ => ((σ.abs_proj_le ..).trans (σ.norm_Z_le _)).trans (st.mass_le _)⟩
    ⟨_, f.1, rfl⟩ ⟨_, f.2, map_neg ..⟩ _

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ)

variable (y Y k) in
structure IsGood (N : ℝ) : Prop where
  add : AddsOn t Y
  nonneg : 0 ≤ N
  le {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X : 𝔸.Mod R} : Nil Y X.obj → |t R X| ≤ N * ‖X‖
  converges : Converges t Y
  dvd : y ∣ Y ^ 2 * k

variable (y) in
def Nearly (z : Form 𝒜) (ε : ℝ) (Q : ∀ {R : Type} [Ring R] [BigLength R], 𝔸.Large R → Prop) : Prop := ∃ C ≥ 0, ∀ n : ℕ, ∃ C' ≥ 0,
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (X : 𝔸.Mod R), Kills (y ^ n) (𝟙 X.obj) → Q X.obj → |t R X| ≤ ε * ‖X‖ + C * ‖res y X‖ + C' * ‖res z X‖

variable {K t}
include reg

end FormsAsCovers.Boundary.Flat
