import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem c6_add {x y : ℂ_[p]} {s : ℝ} (a : ‖x - y‖ ≤ s) (b : ‖y‖ ≤ s) : ‖x‖ ≤ s := by
  simpa using (norm_add_le_max _ _).trans (max_le a b)
theorem c6_tr {x y z : ℂ_[p]} {s : ℝ} (a : ‖x - z‖ ≤ s) (b : ‖y - z‖ ≤ s) : ‖x - y‖ ≤ s := by
  simpa using (padicComplex_norm_sub_le_max₄ _ _).trans (max_le a b)
theorem c6_le {x y e : ℂ_[p]} {t : ℝ} {k : ℕ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (t0 : 0 ≤ t) (t1 : (p : ℝ)⁻¹ ≤ t ^ p ^ k) (h : ‖x ^ p ^ k - y ^ p ^ k - e‖ ≤ (p : ℝ)⁻¹) : ‖x - y‖ ≤ t ↔ ‖e‖ ≤ t ^ p ^ k := by
  have f := (r1_frob (Fact.out : p.Prime) k a b).trans (mul_le_of_le_one_right (norm_nonneg _) ((padicComplex_norm_sub_le_max₄ _ _).trans (max_le a b)))
  rw [padicComplex_norm_prime₄, norm_sub_rev] at f
  rw [norm_sub_rev] at h
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) t0 (pow_ne_zero k (Fact.out : p.Prime).ne_zero), ← norm_pow]
  exact ⟨c6_add ((c6_tr h f).trans t1), c6_add ((c6_tr f h).trans t1)⟩
theorem exists_unique_zero_of_limit {Z F : Type} (S : Z → Prop) (U : Z → ℂ_[p]) (ev θ : Z → F → ℂ_[p]) (A : F → ℝ → Prop) {r₀ B : ℝ} {t π o : ℂ_[p]} (t0 : 0 < ‖t‖) (p0 : 0 < ‖π‖) (p1 : ‖π‖ < 1) (B0 : 0 < B)
    (sur : ∀ c, ‖c - o‖ ≤ ‖t‖ → ∃ z, S z ∧ U z = c) (ser : ∀ z a, S z → A a r₀ → ∃ c : ℕ → ℂ_[p], c 1 * U z = θ z a ∧ ∀ z', S z' → HasSum (fun n => c n * (U z' - U z) ^ n) (ev z' a))
    (nrm : ∀ z a, S z → A a r₀ → (‖U z - o‖ ≤ ‖t‖ * ‖π‖ ^ 2 → ‖ev z a‖ ≤ B * (‖t‖ * ‖π‖ ^ 2)) ∧ (‖t‖ * ‖π‖ ^ 2 < ‖U z - o‖ → ‖ev z a‖ = B * ‖U z - o‖))
    (ex : ∀ r > 0, ∃ a, A a r ∧ A a r₀) (cl : ∀ z a r a' r', S z → A a r → A a' r' → ‖ev z a - ev z a'‖ ≤ max r r') :
    ∃ z, S z ∧ ‖U z - o‖ ≤ ‖t‖ * ‖π‖ ^ 2 ∧ (∀ a r, A a r → ‖ev z a‖ ≤ r) ∧ (∀ a, A a r₀ → ‖θ z a‖ = B * ‖U z‖) ∧ ∀ z', S z' → (∀ a r, A a r → ‖ev z' a‖ ≤ r) → U z' = U z := by
  have d1 : ‖t‖ * ‖π‖ ^ 2 < ‖t‖ * ‖π‖ := mul_lt_mul_of_pos_left (pow_lt_self_of_lt_one₀ p0 p1 one_lt_two) t0
  have d2 : ‖t‖ * ‖π‖ ≤ ‖t‖ := mul_le_of_le_one_right t0.le p1.le
  have d3 : ‖π‖ * (‖t‖ * ‖π‖) = ‖t‖ * ‖π‖ ^ 2 := by ring
  have d0 : 0 < ‖t‖ * ‖π‖ ^ 2 := by positivity
  generalize ‖t‖ * ‖π‖ ^ 2 = δ at *
  have su : ∀ z c, ‖U z - o‖ ≤ δ → ‖c‖ ≤ ‖t‖ → ∃ z', S z' ∧ U z' - U z = c ∧ U z' - o = c + (U z - o) := fun z c h i => by
    obtain ⟨z', a, e⟩ := sur (c + U z) (by rw [add_sub_assoc]; exact (norm_add_le_max _ _).trans (max_le i (h.trans (d1.le.trans d2))))
    exact ⟨z', a, by simp [e], by rw [e, add_sub_assoc]⟩
  have key : ∀ z a, S z → ‖U z - o‖ ≤ δ → A a r₀ → ∃ c, ‖c‖ = B ∧ c * U z = θ z a ∧ ∀ z', S z' → ‖U z' - U z‖ ≤ ‖t‖ * ‖π‖ → ‖ev z' a - ev z a - c * (U z' - U z)‖ ≤ B * ‖π‖ * ‖U z' - U z‖ := fun z a s h m => by
    obtain ⟨c, c1, c2⟩ := ser z a s m
    have mx := norm_coeff_le_maximum_principle (b := fun i => c i * t ^ i) (ε := B * ‖t‖) fun ω w => by
      have u : ‖t * ω‖ = ‖t‖ := by rw [norm_mul, w, mul_one]
      obtain ⟨z', s', e, f⟩ := su z _ h u.le
      have g : ‖U z' - o‖ = ‖t‖ := by rw [f, r1_add (by rw [u]; exact h.trans_lt (d1.trans_le d2)), u]
      exact ⟨_, by simpa only [e, mul_pow, mul_assoc] using c2 z' s', (g ▸ (nrm z' a s' m).2 (g ▸ d1.trans_le d2)).le⟩
    have lp : ∀ z', S z' → ‖U z' - U z‖ ≤ ‖t‖ * ‖π‖ → ‖ev z' a - ev z a - c 1 * (U z' - U z)‖ ≤ B * ‖π‖ * ‖U z' - U z‖ := fun z' s' i => by
      have := lipschitz_norm_series_sub_linear_part_le t0 d2 (V := B * ‖t‖) (fun n => by simpa using mx n) i (by rw [sub_self, norm_zero]; positivity) (c2 z' s') (c2 z s)
      rw [sub_self, sub_zero] at this
      convert this using 2
      field_simp
    refine ⟨c 1, ?_, c1, lp⟩
    obtain ⟨z', s', e, f⟩ := su z (t * π) h (norm_mul t π ▸ d2)
    have g : ‖U z' - o‖ = ‖t‖ * ‖π‖ := by rw [f, r1_add (by rw [norm_mul]; exact h.trans_lt d1), norm_mul]
    have i := lp z' s' (by rw [e, norm_mul])
    rw [e, norm_mul, mul_assoc, d3, sub_right_comm] at i
    have := norm_eq_of_norm_sub_lt_norm₂ ((norm_sub_rev _ _).trans_lt ((c6_add i ((nrm z a s m).1 h)).trans_lt (by rw [(nrm z' a s' m).2 (g ▸ d1), g]; gcongr)))
    rw [(nrm z' a s' m).2 (g ▸ d1), g, norm_mul, norm_mul] at this
    exact mul_right_cancel₀ (by positivity) this
  have iso : ∀ z z' a, S z → S z' → ‖U z - o‖ ≤ δ → ‖U z' - o‖ ≤ δ → A a r₀ → ‖ev z' a - ev z a‖ = B * ‖U z' - U z‖ := fun z z' a s s' h h' m => by
    obtain ⟨c, c1, -, c2⟩ := key z a s h m
    have := c2 z' s' ((c6_tr h' h).trans d1.le)
    obtain e | e := (norm_nonneg (U z' - U z)).eq_or_lt
    · simpa [norm_eq_zero.1 e.symm] using this
    rw [← c1, ← norm_mul]
    refine norm_eq_of_norm_sub_lt_norm₂ (this.trans_lt ?_)
    rw [norm_mul, c1]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right B0 p1) e
  choose a a1 a2 using fun k : ℕ => ex (B * δ * ‖π‖ ^ (k + 1)) (by positivity)
  have mo : ∀ {i j : ℕ}, i ≤ j → B * δ * ‖π‖ ^ j ≤ B * δ * ‖π‖ ^ i := fun h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p0.le p1.le h) (by positivity)
  have : ∀ k : ℕ, ∃ z, S z ∧ ‖U z - o‖ ≤ δ ∧ ‖ev z (a k)‖ ≤ B * δ * ‖π‖ ^ k := fun k => by
    induction k with
    | zero =>
      obtain ⟨z, s, e⟩ := sur o (by simp)
      have : ‖U z - o‖ ≤ δ := by simp [e, d0.le]
      exact ⟨z, s, this, by simpa using (nrm z _ s (a2 0)).1 this⟩
    | succ k ih =>
      obtain ⟨z, s, h, i⟩ := ih
      obtain ⟨c, c1, -, c2⟩ := key z _ s h (a2 k)
      have u : ‖-ev z (a k) / c‖ ≤ δ * ‖π‖ ^ k := by rwa [norm_div, norm_neg, c1, div_le_iff₀' B0, ← mul_assoc]
      have u' := u.trans (mul_le_of_le_one_right d0.le (pow_le_one₀ p0.le p1.le))
      obtain ⟨z', s', e, f⟩ := su z _ h (u'.trans (d1.le.trans d2))
      have := c2 z' s' (e ▸ u'.trans d1.le)
      rw [e, mul_div_cancel₀ _ (norm_pos_iff.1 (c1 ▸ B0)), sub_neg_eq_add, sub_add_cancel] at this
      refine ⟨z', s', f ▸ (norm_add_le_max _ _).trans (max_le u' h), c6_add ((cl _ _ _ _ _ s' (a1 _) (a1 k)).trans (max_le (mo (by omega)) le_rfl)) (this.trans ?_)⟩
      exact (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (by ring)
  choose z s h i using this
  have i' : ∀ n N, N ≤ n → ‖ev (z n) (a N)‖ ≤ B * δ * ‖π‖ ^ N := fun n N l =>
    c6_add ((cl _ _ _ _ _ (s n) (a1 _) (a1 n)).trans (max_le (mo (by omega)) (mo (by omega)))) ((i n).trans (mo l))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one p0.le p1
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := fun n => U (z n)) (fun N => δ * ‖π‖ ^ N) (fun n m N u w => by
    rw [dist_eq_norm, ← mul_le_mul_iff_right₀ B0, ← iso _ _ _ (s m) (s n) (h m) (h n) (a2 N), ← mul_assoc]
    exact (padicComplex_norm_sub_le_max₄ _ _).trans (max_le (i' _ _ u) (i' _ _ w))) (by simpa using lim.const_mul δ))
  have hy : ‖c - o‖ ≤ δ := le_of_tendsto' (hc.sub_const o).norm h
  obtain ⟨y, sy, rfl⟩ := sur c (hy.trans (d1.le.trans d2))
  have y1 : ∀ N, ‖ev y (a N)‖ ≤ B * δ * ‖π‖ ^ N := fun N => by
    have := ge_of_tendsto (b := ‖ev y (a N)‖) (((hc.const_sub (U y)).norm.const_mul B).add_const (B * δ * ‖π‖ ^ N)) ((eventually_ge_atTop N).mono fun n l => by
      rw [← iso _ _ _ (s n) sy (h n) hy (a2 N)]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add_right (i' n N l) _))
    simpa using this
  refine ⟨y, sy, hy, fun b r m => ?_, fun b m => ?_, fun y' s' w => ?_⟩
  · have := ge_of_tendsto' (b := ‖ev y b‖) ((tendsto_const_nhds (x := r)).max (lim.const_mul (B * δ))) fun N =>
      c6_add ((cl _ _ _ _ _ sy m (a1 N)).trans (max_le_max_left _ (mo (by omega)))) ((y1 N).trans (le_max_right _ _))
    rwa [mul_zero, max_eq_left (by simpa using cl _ _ _ _ _ sy m m)] at this
  · obtain ⟨c, c1, c2, -⟩ := key y b sy hy m
    rw [← c2, norm_mul, c1]
  have h' : ‖U y' - o‖ ≤ δ := not_lt.1 fun l => by
    have := (w _ _ (a1 0)).trans (mo (Nat.zero_le _))
    rw [(nrm _ _ s' (a2 0)).2 l, pow_zero, mul_one, mul_le_mul_iff_right₀ B0] at this
    exact l.not_ge this
  have := ge_of_tendsto' (b := B * ‖U y' - U y‖) (lim.const_mul (B * δ)) fun N => by
    rw [← iso _ _ _ sy s' hy h' (a2 N)]
    exact (padicComplex_norm_sub_le_max₄ _ _).trans (max_le ((w _ _ (a1 N)).trans (mo (by omega))) (y1 N))
  rw [mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this B0))
end ProPGrothendieck.CurveTowers.C
