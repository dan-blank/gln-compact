import GaussianModel.Foundations.LargeExtensions.Splitting.Defs
import GaussianModel.Foundations.LargeExtensions.Roots.ConstantSummands

noncomputable section
namespace GaussianFoundations.Splitting.Tilt
open Lin.Sub Topology Roots
open Filter hiding map comap
variable {L : Lin} {ι α : Type} [Finite ι] {X Y Z : L.Sub ι} {s s' ε : ℝ}

section
variable [Ranked L] [Degrees L] (t : Tilt (L.Sub ι)) {t' : Tilt (L.Sub ι)} (D : ι → L.Div)

protected theorem le_h0 (x : Bdl X) (w) : t.deg D X + w * rk X ≤ t.h0 D w := by simpa using (t.hn D).le_h0 (isSubbundlePair_bot Bdl.top) x bot_le le_top w

variable [Complete L]

protected theorem bundle_tilt_step (s) : Bdl (t.step D s) := (t.hn D).step_mem (isSubbundlePair_bot Bdl.top) s
protected theorem h0_step (s) : t.h0 D (-s) = t.deg D (t.step D s) - s * rk (t.step D s) := by simpa using (t.hn D).h0_step (isSubbundlePair_bot Bdl.top) s
theorem deg_le_step (x : Bdl X) (s) : t.deg D X - s * rk X ≤ t.deg D (t.step D s) - s * rk (t.step D s) := by
  linarith [t.le_h0 D x (-s), t.h0_step D s]

theorem exists_step_near (Z : L.Sub ι) (e : 0 < ε) : ∃ a s, dist ((cons a Z nil).step 0 s) Z < ε := by
  obtain ⟨X, x, d⟩ := Metric.mem_closure_iff.1 (Degrees.dense Z) ε e
  obtain ⟨n, h⟩ := exists_nat_gt (ht X / (ε - dist Z X))
  rw [div_lt_iff₀ (sub_pos.2 d), dist_comm] at h
  refine ⟨2 * n, n, lt_of_mul_lt_mul_left ?_ n.cast_nonneg⟩
  have k := (cons (2 * n) Z nil).deg_le_step 0 x n
  have p := ht_nonneg ((cons (2 * n) Z nil).bundle_tilt_step 0 n)
  generalize (cons (2 * n) Z nil).step 0 n = Y at k p
  simp [Tilt.deg] at k; rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at h ⊢; linarith

variable {t} {c : Cut L}

end

variable [Sited L] [Degrees L] [Invariant L] [Complete L] (t : Tilt (L.Sub ι)) (D : ι → L.Div)

theorem harderNarasimhan_step_perm (p : IsSubbundlePair X Y) (g s) : ((t.map (perm g ·)).hn D).step (perm g X) (perm g Y) s = perm g ((t.hn D).step X Y s) :=
  (HarderNarasimhanLattice.Scales.of_surjective (φ := (perm g ·)) p zero_le_one (fun Z z l l' => by simp [z, l, l', p.1, Tilt.deg, deg_perm, ← Hom.map_inf])
    fun Z z l l' => ⟨perm g⁻¹ Z, by simpa, (perm g).le_iff.1 (by simpa), (perm g).le_iff.1 (by simpa), by simp⟩).step_eq s

variable {t} {S : Set Site} (h : t.All (On S).Mem)
include h

theorem All.on_harderNarasimhan_step (x : On S X) (y : On S Y) (p : IsSubbundlePair X Y) (s) : On S ((t.hn D).step X Y s) := by
  obtain ⟨R, c, k, a, b⟩ := Site.exists_large ((t.all eventually_on).eventually.and ((eventually_on X).and (eventually_on Y)))
  refine ⟨S ∩ R, Set.inter_subset_left, c.mono Set.inter_subset_right, fun g f => ?_⟩
  rw [← t.harderNarasimhan_step_perm D p, ((h.and k).imp fun Z o => On.fixed (On.inter o.1 o.2) f).map_eq, map_id, On.fixed (On.inter x a) f, On.fixed (On.inter y b) f]

theorem All.on_step (s) : On S (t.step D s) := h.on_harderNarasimhan_step D (On _).bot (On _).top (isSubbundlePair_bot Bdl.top) s

end GaussianFoundations.Splitting.Tilt
