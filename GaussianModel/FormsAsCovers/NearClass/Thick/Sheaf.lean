import GaussianModel.FormsAsCovers.NearClass.Thick.Main
import GaussianModel.FormsAsCovers.NearClass.Lift.Functor

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Near

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Mods Cox Real Finset Filter Topology
open Infinity.Thickness (Thick isTriClass_thick ext_of cos_maximalWidth mass_res_le subtheory)
open scoped ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y : Form 𝒜} {a γ : G}

theorem hl_cone_times_eq_zero {N : GrMod 𝒜 (ModuleCat.{0} R)} (m : 𝔸.Good N a) (n : 𝔸.Good N (a + y.g)) (_ : Mono (((toTwistF 𝒜 _ y.cen y.g).app N).app a))
    (fin : elen (N.obj a) ≠ ⊤) (j) (z : j ≠ 0) : (Descent.cone (((𝔸.of R).obj N).times y.cen y.g)).hl a j = 0 := by
  obtain ⟨_, _, e, v, w⟩ := exists_homologyLength_eq_add (Descent.tri_cone (((𝔸.of R).obj N).times y.cen y.g)) a j
  rw [cohomologyLength_twist₂, cohomologyLength_of_good₂ n, ite_eq_right z, eq_comm, add_eq_zero] at v
  rw [cohomologyLength_of_good₂ m] at w
  have : IsIso ((𝔸.toH₀ R a).app ((𝟭 _).obj N)) := (Axes.good_iff.1 m).1
  have : IsIso ((𝔸.toH₀ R a).app ((GrMod.twistF 𝒜 _ y.g).obj N)) := (Axes.good_iff.1 (good_twist.2 n)).1
  rw [e, v.2, zero_add]
  split_ifs at w with k
  · rw [k, ← hrank_comp_iso _ ((𝔸.twistOf R y.g).hom.app N), toTwist_of, hrank_of_map_eq_imageLength, imageLength_of_mono] at w
    exact (ENNReal.add_left_inj fin).1 (w.symm.trans (zero_add _).symm)
  · exact (add_eq_zero.1 w.symm).1

theorem row_eq_chi {M : 𝔸.Mod R} (h : ∀ j ≠ 0, M.obj.hl a j = 0) : row M a = M.obj.chi a := by
  rw [row, finiteSupportSum, ite_eq_left ⟨0, fun j l => h j (by simpa using l)⟩, tsum_eq_single 0 h, chi, finsum_eq_single _ 0 fun j n => by simp [h j n]]
  simp

variable [NeZero r] [Module ℝ G] [Algebra ℚ R] {P A : Type} [Ring A] (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {𝔽 : Lift.Frame A 𝔸}
  (nef : ∀ g ∈ K.nef, g ∈ 𝔽.nef) (unit : ∀ g, 0 ≤ K.ord g → IsUnit (𝔽.val (K.eqn g))) (pos : 0 ≤ K.ord γ)
include reg nef unit pos

theorem thickOn_complex (E : Lift.Sheaf 𝔽 R) : ThickOn K γ E.complex := by
  obtain ⟨x, h⟩ := K.absorbs (-γ)
  obtain ⟨C, _, twist⟩ := Infinity.Thickness.exists_twist_le (R := R) K.toAmple (|x| • 𝔸.h)
  have lim a : Tendsto (fun δ : ℝ => (res (K.form (δ • γ)) E.complex).obj.chi a) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨c, p, le⟩ := Infinity.Thickness.exists_twist_le (R := R) K.toAmple a
    refine Infinity.Thickness.tendsto_res (ξ := fun δ => K.form (δ • γ)) K.toAmple (fun _ => rfl) (𝔸.chi_additive R a) p (fun M => ?_) _
    have := ((K.isTest_chi reg fun _ => True).le (M := ob ((tw ((1 : ℝ) • a)).obj M)) trivial).trans_eq ((one_mul _).trans mass_isoClass)
    have := (congrArg abs ((𝔸.chi_additive R 0).iso (outIso _))).ge.trans (this.trans (le 1 (by simp) M))
    simpa [chi] using this
  have sum := ((tendsto_finsetSum (range (r + 1)) fun n _ => (lim (n • 𝔸.h + |x| • 𝔸.h)).abs).const_mul (r + 1 : ℝ)).const_mul C
  simp only [abs_zero, sum_const_zero, mul_zero] at sum
  refine squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun δ ⟨p, l⟩ => ?_) sum
  refine (FinPart.isNorm.iso (twAdd (a := |x| • 𝔸.h) _ rfl ≪≫ twZero _ (by simp))).ge.trans ((twist (-1) (by simp) _).trans
    (mul_le_mul_of_nonneg_left (norm_le_rows _ fun n k => ?_) ‹_›))
  have m := add_mem (nsmul_mem K.mem n) (K.nef.smul_mem (abs_nonneg x) K.mem)
  have m' : n • 𝔸.h + |x| • 𝔸.h + δ • γ ∈ K.nef := by
    convert add_mem (K.nef.smul_mem (sub_pos.2 l).le m) (K.nef.smul_mem p.le (add_mem (nsmul_mem K.mem n) (K.mono h (le_abs_self x)))) using 1; module
  have eff : 0 ≤ K.ord (δ • γ) := by rw [map_smul]; exact smul_nonneg p.le pos
  have mono a : Mono (((toTwistF 𝒜 _ (K.form (δ • γ)).cen (K.form (δ • γ)).g).app E.mod).app a) := by
    refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (((unit _ eff).map E.act).smul_eq_zero.1 ?_))
    have := (filtMod_act (h := E.act_full) (x := (K.form (δ • γ)).x) (by simpa using (K.form (δ • γ)).mem) v).symm.trans (congrArg Subtype.val z)
    rwa [show (K.form (δ • γ)).x = K.eqn _ from ite_eq_left eff] at this
  rw [row_tw, row_eq_chi (M := res _ E.complex) (hl_cone_times_eq_zero (y := K.form (δ • γ)) (Lift.Filtered.good E.exact ⟨_, nef _ m⟩)
    (Lift.Filtered.good E.exact ⟨_, nef _ m'⟩) (mono _) (by have := E.finite ⟨_, nef _ m⟩; rwa [← E.full_sec] at this))]
  exact (le_abs_self _).trans (single_le_sum (f := fun n : ℕ => |(res _ E.complex).obj.chi (n • 𝔸.h + _)|) (by simp) (mem_range_succ_iff.2 k))

end FormsAsCovers.Near
