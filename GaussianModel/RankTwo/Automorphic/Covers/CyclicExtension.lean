import GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension
import GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import GaussianModel.RankTwo.BaseField.RayClass.LargerCovers

noncomputable section
namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers Filter Topology Metric RayClassTheory
open GaussianFoundations.Ideles (DegOne)
open Maass.Legs (Selects)
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {div : Place F → L.Div} {div' : Place E → L.Div} (P : RayClassTheory.Part div N) (P' : RayClassTheory.Part div' N)

instance (d) : CompactSpace (U d) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j

theorem degOne_iff {Q : Place F → Prop} : (∀ᶠ v in degOne F, Q v) ↔ ∀ᶠ v : DegOne F in cofinite, Q v := by
  rw [degOne, ← subtype_coe_map_comap, Subtype.val_injective.comap_cofinite_eq]; rfl

theorem eventually_near (s : P.S) {ε : ℝ} (e : 0 < ε) (sub : ball 1 ε ⊆ (P.S : Set Z)) {Q : DegOne F → Prop} (h : ∀ᶠ 𝔭 in cofinite, Q 𝔭) :
    ∀ᶠ t in atTop, ∃ 𝔭 w, Q 𝔭 ∧ IsConj (P.Fr 𝔭) w ∧ dist (w.1 * Z.real (-t)) s < ε := by
  let A := Set.range fun c : P.S => c.1 * s * c.1⁻¹
  let f z := max (ε - infDist z A) 0
  have c : Continuous f := by fun_prop
  have near {z} (n : f z ≠ 0) : ∃ c : P.S, dist z (c.1 * s * c.1⁻¹) < ε :=
    Set.exists_range_iff.1 ((infDist_lt_iff (Set.range_nonempty _)).1 (by simpa [f] using n))
  have k : HasCompactSupport f := .intro (isCompact_closedBall 1 (ε + dist s.1 1)) fun z => not_imp_comm.1 fun n =>
    let ⟨c, l⟩ := near n
    (dist_triangle ..).trans (add_le_add l.le (by rw [← dist_mul_left c.1 s.1, ← dist_mul_right (c.1 * s) _ c.1⁻¹]; simp))
  have lim := P.chebotarev f c k (fun z => not_imp_comm.1 fun n => by
    obtain ⟨c, l⟩ := near n
    exact (P.S.mul_mem_cancel_right (c * s * c⁻¹)⁻¹.2).1 (sub (by
      rw [mem_ball, ← dist_mul_right _ _ (c * s * c⁻¹).1, one_mul, Subgroup.coe_inv, inv_mul_cancel_right]; exact l))) fun g m z => by
    have : (g * · * g⁻¹) '' A = A := by
      rw [← Set.range_comp]; refine .trans ?_ ((mul_left_surjective (⟨g, m⟩ : P.S)).range_comp _); simp [Function.comp_def, mul_assoc]
    have i := infDist_image (Φ := (g * · * g⁻¹)) (x := z * g) (t := A) (.of_dist_eq (by simp))
    rw [this] at i; simp only [f, ← i]; simp [mul_assoc]
  have pos := mul_pos (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F))) <|
    c.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := MeasureTheory.volume) (x := s.1) k (fun _ => le_max_right ..)
      (by simpa [f, infDist_zero_of_mem (show s.1 ∈ A from ⟨1, by simp⟩)])
  filter_upwards [lim.eventually_ne pos.ne', (eventually_cofinite.1 h).eventually_all.2 fun 𝔭 _ =>
    eventually_ge_atTop (Z.pos (P.Fr 𝔭) - Z.pos s + ε)] with t n large
  obtain ⟨𝔭, n⟩ : ∃ 𝔭, f (P.Fr 𝔭 * Z.real (-t)) ≠ 0 := by contrapose! n; simp only [n, mul_zero, tsum_zero]
  obtain ⟨c, l⟩ := near n
  refine ⟨𝔭, c⁻¹ * P.Fr 𝔭 * c, by_contra fun b => ?_, isConj_iff.2 ⟨c⁻¹, by simp⟩, ?_⟩
  · have := (abs_lt.1 ((Z.abs_pos_sub_le ..).trans_lt l)).1
    simp at this; linarith [large 𝔭 b]
  · rw [← dist_mul_left c.1, ← dist_mul_right _ _ c.1⁻¹]; convert l using 2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, Z.real_comm (-t) c.1⁻¹, mul_inv_cancel_left]

theorem mem_of_frobenius {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (π : P.S →* K) (c : Continuous π)
    {C : Set K} (cl : IsClosed C) (h : ∀ᶠ 𝔭 in cofinite, ∀ w, IsConj (P.Fr 𝔭) w → π w ∈ C) (s) : π s ∈ C := by
  by_contra n
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 ((by fun_prop : Continuous fun x : P.S × K => π x.1 * x.2).tendsto' (s, 1) _ (mul_one _)
    (cl.compl_mem_nhds n))
  obtain ⟨ε, e, a⟩ := Metric.mem_nhds_iff.1 a
  obtain ⟨δ, d, o⟩ := Metric.isOpen_iff.1 P.isOpen 1 P.S.one_mem
  let r (t) : P.S := ⟨Z.real t, real_mem P.isOpen t⟩
  obtain ⟨k, m, 𝔭, w, q, j, l⟩ := (((mapClusterPt_one_atTop_pow (π (r 1))).frequently b).and_eventually
    (eventually_near P s (lt_min e d) ((ball_subset_ball inf_le_right).trans o) h).natCast_atTop).exists
  have : r (-k) * r 1 ^ k = 1 := by
    have (k : ℕ) : Z.real k = Z.real 1 ^ k := by induction k <;> simp [Z.real_add, pow_succ, *]
    ext; simp [r, ← this, ← Z.real_add]
  exact @sub (w * r (-k), _) ⟨a (l.trans_le inf_le_left), m⟩ (by simpa only [← map_pow, ← map_mul, mul_assoc, this, mul_one] using q w j)

variable (F) in
def down (w : DegOne E) : DegOne F := ⟨below F w.1, (pnorm_below (F := F) w.2).symm ▸ w.2⟩

variable (tower : ∀ᶠ x in likely Θ.primes, ∀ w : DegOne E, Selects Θ.primes div' x.1 x.2 w → Selects Θ.primes div x.1 x.2 (below F w.1))
include tower

theorem likely_down : ∀ᶠ x in likely Θ.primes, ∀ w : DegOne E, Selects Θ.primes div' x.1 x.2 w → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 →
    ∃ c : P.S, (c * P.Fr (down F w) * c⁻¹).1 = u := by
  filter_upwards [tower, P.period, period_unique N P.lie] with x t h unique w s u per pos
  obtain ⟨y, j, per'⟩ := h (down F w) (t w s)
  obtain ⟨c, rfl⟩ := isConj_iff.1 j
  exact ⟨c, unique _ per' _ per (by simp [pos, P.pos_Fr, RayClassTheory.pnorm_eq (𝔭 := down F w) (t w s).mem])⟩

theorem part_le : P'.S ≤ P.S := P'.le_of_most P.isOpen <|
  ((likely_down P tower).filter_mono most_le_likely).mono fun _ h w s u a b => let ⟨_, e⟩ := h w s u a b; e ▸ Subtype.prop _

theorem conj_down : ∀ᶠ w in cofinite, ∃ c : P.S, (c * P.Fr (down F w) * c⁻¹).1 = P'.Fr w := by
  refine RayClassTheory.eventually_degOne.1 ((P'.factors.exists_selects ((likely_down P tower).and P'.period)).mono fun p h w e => ?_)
  obtain ⟨v, -, s, a, b⟩ := h _ (Maass.Legs.mem_primesAbove_of_eq e) ∅ (by simp)
  obtain ⟨y, j, per⟩ := b w s
  obtain ⟨c, rfl⟩ := isConj_iff.1 j
  obtain ⟨d, k⟩ := a w s _ per (by simp [P'.pos_Fr, e])
  exact ⟨⟨c.1⁻¹, part_le P P' tower c⁻¹.2⟩ * d, by simpa [mul_assoc] using congr(c.1⁻¹ * $k * c.1)⟩

end Automorphic
