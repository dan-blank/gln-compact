import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PartitionOfUnity
import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.PolynomialSizes
import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.DivisorPowers

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Grand.Limit hiding Tame
open Polar Filter Topology Matrix Metric
open FormsAsCovers.Infinity.Norm (Setup Atlas Line Term poly Two)
open scoped ContDiff

variable {P : Type} {Y : Tests.Space P} {n m N : ℕ} {F : Setup Y} {A : Atlas n F.toFibre} {l : Line F} {D : P → ℝ}
  {h : Matrix (Fin n) (Fin n) ℂ} {δ B a b : ℝ} {x : Point n} {v w : Point n → ExteriorFockSpace (Idx n)}

variable (A l D m) in
def Weighs (w : Point n → ExteriorFockSpace (Idx n)) (c : ℝ) : Prop := ∃ G : List (Term F (m + 1)),
  (∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn D) b χ → T.IsTest (T.LiesOn D) (c * b) (T.op (poly l.g G) χ)) ∧
    (∀ a ∈ G, A.TendsToConstantAtEscape D a.f) ∧ ∀ x ∈ A.points D, A.Presents x G w

theorem Weighs.add (h : Weighs m A l D v a) (k : Weighs m A l D w b) : Weighs m A l D (v + w) (a + b) := by
  obtain ⟨⟨G, s, f, p⟩, G', s', f', p'⟩ := And.intro h k
  refine ⟨G ++ G', ?_, List.forall_mem_append.2 ⟨f, f'⟩, fun x m => (p x m).add (p' x m)⟩
  filter_upwards [s, s'] with T s s' c χ t
  rw [show poly l.g (G ++ G') = poly l.g G + poly l.g G' by simp [poly], add_mul]
  simpa using (s c χ t).add (s' c χ t)

theorem Weighs.congr (h : Weighs m A l D v a) (e : ∀ x ∈ A.points D, v =ᶠ[𝓝 x] w) (le : a ≤ b) : Weighs m A l D w b :=
  h.imp fun _ ⟨s, f, p⟩ => ⟨s.mono fun _ s c χ t => (s c χ t).of_le (mul_le_mul_of_nonneg_right le t.nonneg), f, fun x m => (p x m).congr (e x m)⟩

def Sized.frame (s : Sized B h) : Frame n := ⟨h, h⁻¹, 1, 1, 1, one_ne_zero, nonsing_inv_mul _ s.1, by simp⟩

@[simp] theorem Sized.map (s : Sized B h) : s.frame.map = move h 1 := by simp only [Frame.map, frame, map_one]

variable [NeZero n]

theorem one_le (l : 2 ≤ B) (i k : Fin n) : ‖(1 : Matrix _ _ ℂ) i k‖ ≤ B := norm_matrix.1 (norm_unit.trans (by linarith)) i k

theorem Sized.frame_le (s : Sized B h) (l : 2 ≤ B) : s.frame.EntriesBoundedBy₄ B :=
  ⟨s.2, s.3, by simpa only [frame, map_one] using one_le l, by simpa only [frame, map_one] using one_le l, by simp [frame]; linarith⟩

def bare : Invariants n →L[ℝ] Point n := LinearMap.toContinuousLinearMap
  ⟨⟨fun v => (fun i k => v.1 (i, k), 0), fun _ _ => Prod.ext rfl (by simp)⟩, fun _ _ => Prod.ext rfl (by simp)⟩

theorem dist_bare {v : Invariants n} : dist (bare v).1 unit ≤ δ ↔ dist v.1 (origin n).1 ≤ δ := by
  simp only [dist_pi_le_iff', Prod.forall]; rfl

def bump {V : Type} (pos : 0 < δ) (v : V) : ContDiffBump v := ⟨δ / 8, δ / 4, by linarith, by linarith⟩

def tip (pos : 0 < δ) (v : Invariants n) : ℝ := bump pos (origin n).1 v.1 * bump pos (0 : Fin n × Fin n → Fin n × Fin n → ℂ) v.2

theorem dist_origin_le_of_cutoff_ne_zero {pos : 0 < δ} {v : Invariants n} (ne : tip pos v ≠ 0) : dist v (origin n) ≤ δ / 4 :=
  max_le (not_lt.1 fun l => left_ne_zero_of_mul ne (ContDiffBump.zero_of_le_dist _ l.le)) (by
    rw [show (origin n).2 = 0 by ext; simp [origin, invar, outerProductEntry]]
    exact not_lt.1 fun l => right_ne_zero_of_mul ne (ContDiffBump.zero_of_le_dist _ l.le))

theorem near_of_close (c : dist (invar x) (origin n) ≤ δ) : dist x.1 unit ≤ δ := (dist_bare (v := invar x)).2 ((le_max_left ..).trans c)

def tips (pos : 0 < δ) (N : ℕ) (h : Matrix (Fin n) (Fin n) ℂ) : Point n → ℝ := spread N h fun x => tip pos (invar x)

theorem Tiny.tips_eq (t : Tiny n N δ) (pos : 0 < δ) {γ} (m : γ ∈ congruence n N) (l : dist (move h γ.1 x).1 unit ≤ δ) :
    tips pos N h x = tip pos (invar (move h γ.1 x)) := t.spread_eq (fun _ ne => near_of_close ((dist_origin_le_of_cutoff_ne_zero ne).trans (by linarith))) m l

theorem phase_invariant_tips {pos : 0 < δ} : IsUnitScalingInvariant (tips pos N h) := fun c d e x => by simp only [tips, spread, move_rescale, phase_invariant_invar c d e]

variable [Divisors P] {L : Labels n P} {κ : L.Cell}

variable (L A D) in
structure Ready (N : ℕ) (κ : L.Cell) (δ : ℝ) (R : Frame n) (S : ℝ) : Prop where
  convex (u) : u ∈ Y.Convex ↔ IsConvex u
  z : F.z = L.z
  three : 3 ≤ N
  concave : F.Concave D
  labels : A.At = L.Lies N κ
  lifts : ∀ x ∈ A.points D, L.Lifts F.toFibre x ∧ L.Flat F.H x
  cuts : Cuts L N κ R δ
  calm : NearlyConvexOnPatch L N κ R δ F.H
  mem (x : Point n) : Close δ (R.map x) → x.2.1 ≠ 0 → x.2.2 ≠ 0 → x ∈ A.Ω
  period : ∃ σ, F.Dom S σ ∧ ∀ p x, L.HasLabelModulo N κ p x → Close δ (R.map x) → σ p = period L p
  governs : Governs L N κ R δ fun p => S * F.H p

theorem Ready.exists_coord {R S f c} (r : Ready A D L N κ δ R S) (pos : 0 < δ) (one : 1 ≤ S) (p : 0 < c) (k : ∀ v, Mild f v c)
    (sub : f.support ⊆ closedBall (origin n) (δ / 4)) : ∃ φ : F.coords, Lifted L N κ R δ f φ ∧ (∀ p, |φ.1 p| ≤ 2 * c * S) ∧
      F.Dom (2 * c * S) (F.z * φ.1) ∧ F.Dom ((2 * c * S) ^ 2) (F.z * φ.1 ^ 2) := by
  have s : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun v => (k v).1.self_of_nhds.of_le (by norm_cast)
  obtain ⟨φ, -, -, l⟩ := r.cuts f s (sub.trans (closedBall_subset_closedBall (by linarith)))
  have dom {c} {φ : P → ℝ} (d : Dominates (fun p => c * (S * F.H p)) fun p => L.z p * φ p) : F.Dom (c * S) (F.z * φ) :=
    ⟨(r.convex _).2 (d.1.congr fun _ => by simp [r.z, mul_assoc]), (r.convex _).2 (d.2.congr fun _ => by simp [r.z, mul_assoc])⟩
  have a := (dom (r.governs p s (k · |>.2) sub l)).mono (b := 2 * c * S) (by nlinarith)
  have b := (dom (r.governs (φ := φ ^ 2) (by positivity) (s.mul s) (fun v => ((k v).mul (k v)).2) (fun _ ne => sub (left_ne_zero_of_mul ne))
    ⟨fun on c => by simp [l.eq on c, sq], fun ne => l.zero (by simpa using ne)⟩)).mono (b := (2 * c * S) ^ 2) (by
      linarith [mul_le_mul_of_nonneg_left one (show 0 ≤ c * c * S by positivity)])
  have le (q) : |φ q| ≤ 2 * c * S := by
    by_cases z : φ q = 0
    · rw [z, abs_zero]; positivity
    obtain ⟨x, on, cl⟩ := l.zero z
    exact le_trans (b := c) (by simpa [l.eq on cl] using (k (invar (R.map x))).2 0 (by simp)) (by nlinarith)
  exact ⟨⟨φ, (⟨⟨_, by positivity, le⟩, ⟨_, by positivity, a⟩, _, by positivity, b⟩ : F.Coord φ)⟩, l, le, a, b⟩

theorem exists_mild_mul_tip (t : Tiny n N δ) (pos : 0 < δ) (C : ℕ) : ∃ E : ℕ, ∀ B ≥ 2, ∀ {h K a}, Sized B h → 0 < K → Bit N δ h B K C a →
    ∀ v : Invariants n, Mild (fun v => a (move h⁻¹ 1 (bare v)) * tip pos v) v (K * B ^ E) := by
  obtain ⟨T, -, mt⟩ := exists_mild (f := tip (n := n) pos) (((ContDiffBump.contDiff _).comp contDiff_fst).mul ((ContDiffBump.contDiff _).comp contDiff_snd))
    (.of_support_subset_isCompact (isCompact_closedBall (origin n) (δ / 4)) fun _ => dist_origin_le_of_cutoff_ne_zero)
  obtain ⟨c, c0, hc⟩ : ∃ c ≥ 0, c = ‖bare (n := n)‖ := ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨E, big⟩ := pol fun B => 2 * ((n * B) ^ 2 * B) * (c + B) ^ 2 + B + n * (B * 2)
  obtain ⟨Q, last⟩ := pol fun B => 8 * (B ^ E) ^ C * (B ^ E) ^ 2 * T
  refine ⟨Q, fun B two h K a s k bit v => ?_⟩
  obtain l | l := lt_or_ge δ (dist v (origin n))
  · exact .zero ((((continuous_id.dist continuous_const).tendsto v).eventually_const_lt l).mono fun v (l : δ < dist v _) =>
      by_contra fun ne => by linarith [dist_origin_le_of_cutoff_ne_zero (right_ne_zero_of_mul ne)]) (by positivity)
  have g := t.sized (dist_bare.2 ((le_max_left ..).trans l))
  have le : ‖bare v‖ ≤ B := norm_prod_le_iff.2 ⟨norm_matrix.2 (g.mono two).2, norm_zero.trans_le (by linarith)⟩
  have := big B two
  have : 0 ≤ 2 * ((n * B) ^ 2 * B) * (c + B) ^ 2 := by positivity
  have : 0 ≤ n * (B * 2) := by positivity
  have one := (((Mild.affine (x := v) (a := c + B) bare 0 (by linarith) (by rw [add_zero]; linarith)).congr (g := bare) (by simp)).comp
    (mild_move (by linarith) s.3 (one_le two) le) (by linarith)).mono (b := B ^ E) (by linarith)
  exact ((one.comp (bit.mild (B ^ E) (by linarith) _ (by simpa using one.2 0 (by simp))
    (by rw [move_fst, mul_one]; exact (s.inv.mul g).mono (by linarith))) (by linarith)).mul (mt v)).mono
      (by linarith [mul_le_mul_of_nonneg_left (last B two) k.le])

end FormsAsCovers.Infinity.Exact
