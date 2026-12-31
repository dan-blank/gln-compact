import GaussianModel.Foundations.Motives.Averages.Marks
import GaussianModel.Foundations.Motives.FlagGeometry.Height
import GaussianModel.Foundations.Motives.FlagGeometry.Moments
import GaussianModel.Foundations.Slopes.SubquotientSlopes

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {w w' : Nat.Primes →₀ ℝ} {s s' a b C : ℝ}
  {m m' : PrimePlace L → L.SubspaceFlag} {y z R : L.SubspaceFlag} {S : Finset Nat.Primes} {X : L.Sub Unit}

variable (L) in
class Averages.Quotients : Prop where
  le {D : PrimeDivisors L Nat.Primes} {w s m S} {K V : L.Sub Unit} (c : ℝ) : Avg D w s m → (∀ ω, (m ω).In (On S ·)) → On Sᶜ K → Bdl K → Bdl V →
    K ≤ V → s * (∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind V) ∂loads D w) - ht V + ht K ≤
      s * (average D w s m).meanOn V + c * (rk V - rk K) + h0 K ⊤ (-c)

theorem _root_.GaussianFoundations.Flag.excess_nonpos_iff {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {c : ℝ} :
    excess y z c ≤ 0 ↔ y ≤ z.shift c := by
  have e := (integrates_excess y z c).unique (integrates_rk_sub (y.shift (-c) ⊔ z) z) (by simp [exc])
  refine ⟨fun h t => ?_, fun h => (integrates_excess y z c).le .zero fun t => (excess_eq_zero₂.2 (by simpa using h (t + c))).le⟩
  simpa using right_eq_sup.1 (eq_of_le_of_mean_le (le_sup_right (a := y.shift (-c)) (b := z)) (by linarith)) (t - c)

variable [Averages L]

namespace Avg
variable (h : Avg D w s m)
include h

theorem integrable (z : L.SubspaceFlag) : Integrable (fun ω => response ω.2 (markOrder D w s ω) (m ω) z) (loads D w) :=
  h.marks.integrable_rampPairing (.const z) (by fun_prop)

theorem integral_pair_le (n : z.In (Neutral ·)) : ∫ ω, pair (m ω) z ∂loads D w ≤ pair (average D w s m) z :=
  (integral_mono (h.marks.integrable (pair · z)) (h.integrable z) fun _ => pair_le_rampPairing ..).trans <| by
    simpa [height_eq_zero.2 n] using integral_rampPairing_le (z := z) h

theorem le_pair (n : z.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, C ≤ pair (m ω) z) : w.degree * C ≤ pair (average D w s m) z := by
  simpa [loads_real_univ h.nonneg] using (integral_mono_ae (integrable_const C) (h.marks.integrable (pair · z)) l).trans (h.integral_pair_le n)

theorem integral_ind_le (b : Bdl X) : ∫ ω, response ω.2 (markOrder D w s ω) (m ω) (ind X) ∂loads D w ≤ (average D w s m).meanOn X + ht X / s := by
  simpa [eht_eq_ofReal_of_finiteHeight b, ht_nonneg b] using integral_rampPairing_le (z := ind X) h

theorem energy_add_le : ‖average D w s m‖ ^ 2 + (average D w s m).height.toReal / s ≤ (∫ ω, ‖m ω‖ ∂loads D w) * ‖average D w s m‖ := by
  rw [← integral_rampPairing_average h, ← integral_mul_const]
  exact integral_mono (h.integrable _) ((h.marks.integrable (‖·‖)).mul_const _) fun _ => le_of_abs_le (abs_rampPairing_le ..)

theorem norm_le : ‖average D w s m‖ ≤ ∫ ω, ‖m ω‖ ∂loads D w := by
  have : 0 ≤ ∫ ω, ‖m ω‖ ∂loads D w := integral_nonneg fun _ => Flag.norm_nonneg _
  nlinarith [h.energy_add_le, div_nonneg (average D w s m).height.toReal_nonneg h.pos.le]

theorem height_le : (average D w s m).height ≤ .ofReal (s * (∫ ω, ‖m ω‖ ∂loads D w) ^ 2 / 4) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (height_average_ne_top h) (by have := h.pos; positivity), mul_div_assoc, ← div_le_iff₀' h.pos]
  linarith [h.energy_add_le, sq_nonneg (2 * ‖average D w s m‖ - ∫ ω, ‖m ω‖ ∂loads D w)]

omit [Averages L] in
theorem integral_le {f : PrimePlace L → ℝ} (n : ∀ ω, 0 ≤ f ω) (l : ∀ᵐ ω ∂loads D w, f ω ≤ C) : ∫ ω, f ω ∂loads D w ≤ w.degree * C := by
  simpa [loads_real_univ h.nonneg] using integral_mono_of_nonneg (.of_forall n) (integrable_const C) l

theorem ht_step_le (t) : ht (average D w s m t) ≤ 2 * s * ∫ ω, ‖m ω‖ ∂loads D w := by
  have r : ‖ind (average D w s m t)‖ ≤ 1 := by simpa using rk_le_top (average D w s m t)
  have a := integral_mono (h.integrable (ind (average D w s m t))) (h.marks.integrable (‖·‖)) fun _ =>
    (le_of_abs_le (abs_rampPairing_le ..)).trans (mul_le_of_le_one_right (by simp) r)
  have b := neg_le_of_abs_le ((abs_pair_le (average D w s m) _).trans (mul_le_of_le_one_right (by simp) r))
  rw [integral_rampPairing_step h] at a
  rw [pair_ind] at b
  rw [mul_right_comm, ← div_le_iff₀ h.pos]; linarith [h.norm_le]

theorem d2_le (k : IsMarks D m') : d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w :=
  (d2_average_le h k).trans (integral_mono_of_nonneg (.of_forall (by simp)) ((h.marks.map₂ k d2).integrable id) (.of_forall fun _ => rampDist_le_l2Dist ..))

theorem d2_le_of_le (k : IsMarks D m') (l : ∀ᵐ ω ∂loads D w, d2 (m ω) (m' ω) ≤ C) : d2 (average D w s m) (average D w s m') ≤ w.degree * C :=
  (h.d2_le k).trans (h.integral_le (by simp) l)

theorem congr (k : IsMarks D m') (e : ∀ᵐ ω ∂loads D w, m ω = m' ω) : average D w s m = average D w s m' :=
  d2_eq_zero.1 (le_antisymm (by simpa using h.d2_le_of_le (C := 0) k (e.mono fun _ e => by simp [e])) (by simp))

theorem unit_loads (l : w.support ⊆ S) : Avg D (.indicator S fun _ _ => 1) 1 (fun ω => (s * w ω.1) • m ω) ∧
    s • average D w s m = average D (.indicator S fun _ _ => 1) 1 fun ω => (s * w ω.1) • m ω := by
  classical
  have k : Avg D (.indicator S fun _ _ => 1) 1 (fun ω => (s * w ω.1) • m ω) :=
    ⟨fun p => by by_cases m : p ∈ S <;> simp [m], one_pos, (IsMarks.of_prime (s * w ·)).map₂ h.marks _⟩
  refine ⟨k, (average_congr h k fun p => .of_forall fun v => ?_).trans (Flag.one_smul _)⟩
  by_cases m : p ∈ S
  · simp [m]
  · simp [m, Finsupp.notMem_support_iff.1 fun k => m (l k)]

omit h [Averages L] in
theorem integral_unit {f : PrimePlace L → ℝ} (i : IsMarks D f) : ∫ ω, f ω ∂loads D (.indicator S fun _ _ => 1) = ∑ p ∈ S, ∫ v, f (p, v) ∂placesOver D p := by
  classical
  rw [integral_loads (fun p => by by_cases m : p ∈ S <;> simp [m]) (Finsupp.support_indicator_subset ..) (f := f) (i.integrable id)]
  exact Finset.sum_congr rfl fun p m => by simp [m]

theorem d2_smul_le_sum (k : Avg D w' s' m') (l : w.support ⊆ S) (l' : w'.support ⊆ S) : d2 (s • average D w s m) (s' • average D w' s' m') ≤
    ∑ p ∈ S, ∫ v, d2 ((s * w p) • m (p, v)) ((s' * w' p) • m' (p, v)) ∂placesOver D p := by
  obtain ⟨a, e⟩ := h.unit_loads l
  obtain ⟨b, f⟩ := k.unit_loads l'
  rw [e, f]; exact (a.d2_le b.marks).trans_eq (integral_unit (a.marks.map₂ b.marks d2))

theorem le_shift (k : IsMarks D m') {c : PrimePlace L → ℝ} (i : Integrable c (loads D w)) (l : ∀ᵐ ω ∂loads D w, m ω ≤ (m' ω).shift (c ω)) :
    average D w s m ≤ (average D w s m').shift (∫ ω, c ω ∂loads D w) :=
  excess_nonpos_iff.1 ((excess_average_le h k i).trans (integral_nonpos_of_ae (l.mono fun _ => excess_nonpos_iff.2)))

theorem const_neutral (n : y.In (Neutral ·)) : average D w s (fun _ => y) = w.degree • y := by
  have k := h.of_marks (.const y)
  have a := k.le_pair n (.of_forall fun _ => (pair_self y).ge)
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) (k.norm_le.trans (h.integral_le (by simp) (.of_forall fun _ => le_rfl))) 2
  refine eq_of_le_pair ?_
  rw [pair_smul_right _ _ h.degree_nonneg, Flag.norm_smul _ h.degree_nonneg]; nlinarith [h.degree_nonneg]

theorem const_const (c : ℝ) : average D w s (fun _ => const c) = const (w.degree * c) := by
  rw [h.const_neutral ((isLat_class Neutral).const c), smul_eq _ h.degree_nonneg, const_comp]

theorem zero : average D w s (fun _ => 0) = 0 := by simpa using h.const_const 0

theorem average_lawSupportedIn (l : ∀ᵐ ω ∂loads D w, (m ω).LawSupportedIn (Icc a b)) : (average D w s m).LawSupportedIn (Icc (w.degree * a) (w.degree * b)) := by
  have e (y : L.SubspaceFlag) (a b) : y.LawSupportedIn (Icc a b) ↔ const a ≤ y ∧ y ≤ const b := by
    simp only [lawSupportedIn_Icc_iff, Flag.le_def, const_apply]
    refine and_congr ⟨fun h t => ?_, fun h => by simpa using h a⟩ (forall_congr' fun t => by split_ifs with k <;> simp [← not_le, k])
    split_ifs with k; exacts [h ▸ y.step_le k, bot_le]
  simp only [e, ← h.const_const] at l ⊢
  exact ⟨by simpa using (h.of_marks (.const (const a))).le_shift h.marks (integrable_const 0) (l.mono fun _ l => by simpa using l.1),
    by simpa using h.le_shift (.const (const b)) (integrable_const 0) (l.mono fun _ l => by simpa using l.2)⟩

theorem d2_const_le (e : w.degree = 1) (f : y.height ≠ ∞) : d2 (average D w s fun _ => y) y ≤ √(2 * y.height.toReal / s) := by
  have k := h.of_marks (.const y)
  have a := integral_rampPairing_le k f
  have b := pow_le_pow_left₀ (Flag.norm_nonneg _) k.norm_le 2
  simp only [response_self_eq_norm_sq, integral_const, loads_real_univ h.nonneg, e, one_smul] at a b
  exact Real.le_sqrt_of_sq_le (by rw [d2_sq, mul_div_assoc]; linarith)

theorem d2_le_integral (e : w.degree = 1) (f : y.height ≠ ∞) (g : z.height ≠ ∞) :
    d2 y z ≤ (∫ ω, rampDist ω.2 (markOrder D w s ω) y z ∂loads D w) + √(2 * y.height.toReal / s) + √(2 * z.height.toReal / s) := by
  linarith [h.d2_const_le e f, h.d2_const_le e g, d2_average_le (h.of_marks (.const y)) (.const z), d2_comm y (average D w s fun _ => y),
    d2_triangle y (average D w s fun _ => y) z, d2_triangle (average D w s fun _ => y) (average D w s fun _ => z) z]

theorem integral_le_pair (e : w.degree = 1) (f : y.height ≠ ∞) (g : z.height ≠ ∞) :
    ∫ ω, response ω.2 (markOrder D w s ω) y z ∂loads D w ≤ pair y z + ‖z‖ * √(2 * y.height.toReal / s) + z.height.toReal / s := by
  linarith [mul_le_mul_of_nonneg_right (h.d2_const_le e f) z.norm_nonneg, integral_rampPairing_le (h.of_marks (.const y)) g,
    le_of_abs_le (abs_pair_sub_le (average D w s fun _ => y) y z)]

theorem d2_add_smul_le (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) {c : PrimePlace L → ℝ} (i : IsMarks D c) (p : ∀ ω, 0 ≤ c ω)
    {ε : ℝ} (e : ∫ ω, c ω ∂loads D w = ε) :
    d2 (average D w s fun ω => m ω + c ω • R) (average D w s m + ε • R) ≤ √(2 * ε * pair (average D w s m) R) := by
  have k := h.marks.map₂ i fun y c => y + c • R
  have q : 0 ≤ ε := e ▸ integral_nonneg p
  have a := pow_le_pow_left₀ (d2_nonneg ..) ((h.of_marks k).d2_le h.marks) 2
  have b := (integral_mono_ae (i.integrable (· * ‖R‖ ^ 2)) (k.integrable (pair · R)) (l.mono fun ω l => le_trans
    (by rw [pair_smul_left _ _ (p ω), pair_self]; linarith) (le_pair_add_left (m ω) (c ω • R) R))).trans ((h.of_marks k).integral_pair_le n)
  simp only [d2_add_self, Flag.norm_smul _ (p _), integral_mul_const, e] at a b
  refine Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans ?_)
  rw [Flag.norm_smul _ q, pair_smul_right _ _ q, pair_smul_right _ _ q]; nlinarith

theorem d2_add_le (e : w.degree = 1) (n : R.In (Neutral ·)) (l : ∀ᵐ ω ∂loads D w, 0 ≤ pair (m ω) R) :
    d2 (average D w s fun ω => m ω + R) (average D w s m + R) ≤ √(2 * pair (average D w s m) R) := by
  simpa using h.d2_add_smul_le n l (.const 1) (by simp) (ε := 1) (by simp [loads_real_univ h.nonneg, e])

end Avg

variable (D p) {Δ : ℝ} (d : 0 < Δ) (f : y.height ≠ ∞) (g : z.height ≠ ∞)
include d f g

theorem d2_le_integral_rampDist :
    d2 y z ≤ (∫ v, rampDist v (Δ * D.ord p v) y z ∂placesOver D p) + √(2 * y.height.toReal / Δ) + √(2 * z.height.toReal / Δ) := by
  simpa only [integral_loads_single zero_le_one, markOrder, Finsupp.single_eq_same, mul_one, one_mul] using
    (avg_single (D := D) (p := p) zero_le_one d (.const y)).d2_le_integral (by simp) f g

theorem integral_rampPairing_le_pair :
    ∫ v, response v (Δ * D.ord p v) y z ∂placesOver D p ≤ pair y z + ‖z‖ * √(2 * y.height.toReal / Δ) + z.height.toReal / Δ := by
  simpa only [integral_loads_single zero_le_one, markOrder, Finsupp.single_eq_same, mul_one, one_mul] using
    (avg_single (D := D) (p := p) zero_le_one d (.const y)).integral_le_pair (by simp) f g

end GaussianFoundations.Motives
