import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.FarCycleGreenSeries
import GaussianModel.FormsAsCovers.FormsAtInfinity.ExactTest.Main

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Filter Topology
open FormsAsCovers.Infinity.Norm (Setup Atlas Line)
open Grand.Limit (Divisors IsConvex SizeLE)
open Polar (large Labels move invar Close)
open scoped Matrix ComplexConjugate

variable {P : Type} [Divisors P] {n m : ℕ} {y₀ : ℝ}

theorem eventually_powers {H : ℕ → P → ℝ} {C S : ℕ} (c : ∀ i, IsConvex (H i)) (s : ∀ i : ℕ, SizeLE (H i) ((i + 2) ^ C)) (le : C ≤ S) :
    ∀ᶠ G in large P, ∀ i : ℕ, IsConvex fun p => (i + 2 : ℝ) ^ (S + 2) * G p - H i p := by
  have p (i : ℕ) : (0 : ℝ) < (i + 2) ^ (S + 2) := by positivity
  filter_upwards [Polar.eventually_series (fun i => (c i).const_mul (inv_pos.2 (p i)).le) (fun i =>
    (((s i).mono (pow_le_pow_right₀ (by norm_cast; omega) le)).const_mul (inv_pos.2 (p i)).le).mono (M' := (((i : ℝ) + 2) ^ 2)⁻¹)
      (le_of_eq (by field_simp; ring))) summable_two] with G h i
  exact ((h i).const_mul (p i).le).congr fun _ => by rw [mul_sub, mul_inv_cancel_left₀ (p i).ne']

theorem y_eq (x : Point n) : yAt x = x.2.2 ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ x.2.1 := by
  simp [yAt, detAt, Matrix.inv_def, Matrix.smul_mulVec, div_eq_inv_mul]

theorem eventually_y (pos : 0 < y₀) : ∀ᶠ δ in 𝓝 0, ∀ x : Point n, Close δ x → ‖yAt x‖ < y₀ := by
  let g (v : Polar.Invariants n) (a : Fin n × Fin n) : ℂ := (Matrix.of fun i k => v.1 (i, k))⁻¹ a.2 a.1
  have c (a) : ContinuousAt (g · a) (origin n) := continuousAt_pi.1 (continuousAt_pi.1 (ContinuousAt.comp_of_eq (x := origin n)
    (f := fun v : Polar.Invariants n => fun i k => v.1 (i, k)) (continuousAt_inverse (g := unit) (by simp [unit])) (by fun_prop) rfl) a.2) a.1
  have t : ContinuousAt (fun v => ‖∑ a, ∑ b, g v a * conj (g v b) * v.2 a b‖) (origin n) :=
    Tendsto.norm (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ((c a).mul (c b).star).mul (g := fun v : Polar.Invariants n => v.2 a b) (by fun_prop))
  filter_upwards [eventually_closedBall_subset (t.eventually_lt_const (u := y₀ ^ 2) (by simpa [origin, invar, Polar.outerProductEntry] using pow_pos pos 2))] with δ s x close
  have e : yAt x = ∑ a, g (invar x) a * Polar.outerProductEntry x a := by
    simp only [y_eq, dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type_right, Polar.outerProductEntry, g, invar]; congr! 2; ring
  refine lt_of_pow_lt_pow_left₀ 2 pos.le (lt_of_eq_of_lt ?_ (s (close_iff.1 close)))
  rw [show ‖yAt x‖ ^ 2 = ‖yAt x * conj (yAt x)‖ by simp [sq], e, map_sum, Finset.sum_mul_sum]
  congr! 3; rw [map_mul, mul_mul_mul_comm]; rfl

theorem exists_ready [NeZero n] (L : Labels n P) (y0 : 0 < y₀) : ∃ M ≠ 0, ∃ y₁ > 0, ∃ δ > 0, ∀ N ≥ 3, M ∣ N → Tiny n N δ ∧
    ∀ κ (h : ℕ → _) (s : ∀ i : ℕ, Sized (n := n) (i + 2) (h i)), ∃ S : ℕ, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} {F : Setup Y} {A : Atlas n F.toFibre} {D},
      (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H → L.IsAtlas A N κ y₀ → F.Concave D → (∀ x ∈ A.points D, ‖yAt x‖ ≤ y₁) →
      ∀ i : ℕ, Ready A D L N κ δ (s i).frame ((i + 2) ^ S) := by
  obtain ⟨M₁, z₁, cuts⟩ := exists_cuts L
  obtain ⟨M₂, z₂, calm⟩ := exists_nearlyConvexOnPatch L
  obtain ⟨M₃, z₃, gov⟩ := exists_governs L
  obtain ⟨M₄, z₄, C, size⟩ := exists_size L
  obtain ⟨y₁, p₁, lifts⟩ := L.eventually_lifts
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  obtain ⟨δ, pos, cuts, calm, gov, size, tiny, small⟩ := (cuts.and (calm.and (gov.and (size.and ((eventually_tiny (n := n)).and (eventually_y (n := n) y0)))))).exists_gt
  refine ⟨(M₁.lcm M₂).lcm (M₃.lcm M₄), Nat.lcm_ne_zero (Nat.lcm_ne_zero z₁ z₂) (Nat.lcm_ne_zero z₃ z₄), _, lt_min p₁ p₂, δ, pos, fun N three d => ⟨tiny N, fun κ h s => ?_⟩⟩
  simp only [Nat.lcm_dvd_iff] at d
  have z : N ≠ 0 := by omega
  have two (i : ℕ) : (2 : ℝ) ≤ i + 2 := by simp
  have dvd {M} (d : M ∣ N) (i) : M * (s i).frame.d ∣ N := (mul_one M).dvd.trans d
  obtain ⟨E, gov⟩ := gov pos N z
  choose G cG sG gov using fun i => gov _ (two i) _ κ ((s i).frame_le (two i)) (dvd d.2.1 i)
  choose σ dσ eσ using fun i => size _ (two i) _ N κ ((s i).frame_le (two i)) z (dvd d.2.2 i)
  choose _ T sT dT using dσ
  choose V cV calm using fun i => (Polar.eventually_convex.and (calm _ N κ z (dvd d.1.2 i))).exists
  refine ⟨C + E + 2, ?_⟩
  filter_upwards [lifts, flat, eventually_powers cG sG (Nat.le_add_left E C), Polar.eventually_absorbs cV, eventually_powers (H := T)
    (fun i => (((dT i).1.add (dT i).2).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by ring) sT (Nat.le_add_right C E)]
  rintro _ lifts flat bG bV bT Y F A D hY ez rfl atlas concave le i
  refine ⟨hY, ez, three, concave, atlas.labels, fun x m => ?_, cuts _ N κ z (dvd d.1.1 i), fun f sm ε p => ?_, fun x c p α => ?_,
    ⟨σ i, ⟨(hY _).2 ((dT i).mono (bT i)).1, (hY _).2 ((dT i).mono (bT i)).2⟩, eσ i⟩,
    fun p a b c e => (gov i p a b c e).mono (((bG i).const_mul p.le).congr fun _ => mul_sub ..)⟩
  · obtain ⟨p, α, det⟩ := A.ne m.1
    exact ⟨lifts F.toFibre hY ez rfl x p det (le_min_iff.1 (le x m)).1, flat x p α det (le_min_iff.1 (le x m)).2⟩
  · obtain ⟨c, c0, big⟩ := bV i
    obtain ⟨v, cv, e⟩ := calm i f sm (ε / c) (by positivity)
    exact ⟨_, (big.const_mul (c := ε / c) (by positivity)).add cv, e.mono fun _ e p x on c u => by rw [e p x on c u]; field_simp; ring⟩
  rw [Sized.map] at c
  have u := ((tiny N).sized (near_of_close (close_iff.1 c))).1
  rw [move_fst, mul_one, Matrix.det_mul] at u
  refine atlas.domain ▸ ⟨p, α, right_ne_zero_of_mul u.ne_zero, lt_of_eq_of_lt ?_ (small _ c)⟩
  simp [y_eq, move, Matrix.mul_inv_rev, Matrix.nonsing_inv_mul_cancel_right _ _ (s i).1]

theorem Falls.mono {N a K K'} {c : Point n → ℝ} (f : Falls N a K c) (l : K ≤ K') : Falls N a K' c :=
  ⟨f.1, f.2, fun g u => let ⟨γ, m, R, two, s, h⟩ := f.3 g u; ⟨γ, m, R, two, s, h.mono (by gcongr)⟩⟩

end FormsAsCovers.Infinity.Exact
