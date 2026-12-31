import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CompactAutomorphismGroup

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Topology PadicInt IntermediateField
open scoped Pointwise
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X} {M : Type} [AddCommGroup M] {𝓕 : Filter M} {h : X.Au → M} {V : X.ValuationRings} {g s : X.Au}
theorem hom_apply_one (H : A.IsHomExtendedByZero 𝓕 h) : h 1 = 0 := by simpa using H.1 1 (one_mem _) 1 (one_mem _)
theorem Hm_map_pow (H : A.IsHomExtendedByZero 𝓕 h) (j : s ∈ A.J) (n : ℕ) : h (s ^ n) = n • h s := by
  induction n with
  | zero => simpa using hom_apply_one H
  | succ n i => rw [pow_succ, H.1 _ (pow_mem j n) _ j, i, succ_nsmul]
theorem exists_surjective_class_eq_mul {f : X.Au → ℤ_[l]} (H : A.IsPadicClass l f) (n : f s ≠ 0) : ∃ c ≠ 0, ∃ f' : X.Au → ℤ_[l], f'.Surjective ∧ A.IsPadicClass l f' ∧ ∀ s, f s = c * f' s := by
  obtain ⟨S, -, e, t, m, ht⟩ := A.lv
  have d : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), X.dim, trdeg_eq_zero, zero_add]
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin ℚ_[p] (S ∪ X.ConstantField₃)) (subset_adjoin _ _ (.inl m)) fun a => ht (a.tower_top _)).2
  obtain ⟨E, _, _, _, _, _, ι, r, lc, -⟩ := ge_gal (K := ℚ_[p]) (S ∪ X.ConstantField₃)
  replace r : ι.range = A.J := r.trans e.symm
  have j g : ι g ∈ A.J := r.le ⟨g, rfl⟩
  have c : Continuous fun g => f (ι g) := continuous_iff_continuousAt.2 fun g => by
    have : Tendsto (fun u => f ((ι g)⁻¹ * ι u)) (𝓝 g) (𝓝 0) := fun W w => by
      obtain ⟨B, ⟨-, ⟨T, a, o⟩, -⟩, b⟩ := H.2.2 W w
      exact ((eventually_all_finite a).2 fun x _ => lc g x).mono fun u k => b _ (o _ (mem_Fx_iff_forall_apply_eq.2 fun x o => o.elim (fun o => (ι g).symm_apply_eq.2 (k x o)) (mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 (mul_mem (inv_mem (j g)) (j u))) x)))
    simpa only [ContinuousAt, ← H.1 _ (j g) _ (mul_mem (inv_mem (j g)) (j _)), mul_inv_cancel_left, add_zero] using this.const_add (f (ι g))
  obtain ⟨g, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have le u : ‖f u‖ ≤ ‖f (ι g)‖ := (em (u ∈ A.J)).elim (fun k => (r.ge k).elim fun y e => e ▸ mx trivial) fun k => by simp [H.2.1 u k]
  have c0 := (norm_pos_iff.2 n).trans_le (le s)
  have c1 := norm_pos_iff.1 c0
  choose f' hf using fun u => show f (ι g) ∣ f u from ⟨⟨f u / f (ι g), by rw [norm_div]; exact div_le_one_of_le₀ (le u) (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ _ (coe_ne_zero.2 c1)).symm⟩
  refine ⟨_, c1, f', fun x => ?_, ⟨fun s a t b => mul_left_cancel₀ c1 (by rw [mul_add, ← hf, ← hf, ← hf, H.1 s a t b]), fun s a => mul_left_cancel₀ c1 (by rw [← hf, H.2.1 s a, mul_zero]), fun W w => ?_⟩, hf⟩
  · obtain ⟨u, e⟩ : f (ι g) * x ∈ Set.range fun g => f (ι g) := denseRange_natCast.induction_on x ((isCompact_range c).isClosed.preimage (continuous_const_mul _))
      fun n => ⟨g ^ n, by simp only [map_pow, Hm_map_pow H (j g), nsmul_eq_mul, mul_comm]⟩
    exact ⟨_, mul_left_cancel₀ c1 ((hf _).symm.trans e)⟩
  obtain ⟨ε, e0, w⟩ := Metric.mem_nhds_iff.1 w
  exact (H.2.2 _ (Metric.ball_mem_nhds 0 (mul_pos c0 e0))).imp fun B a => ⟨a.1, fun u m => w (mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left (by rw [← norm_mul, ← hf]; exact mem_ball_zero_iff.1 (a.2 u m)) c0.le))⟩
theorem exists_compatible_roots_all_orders (x : X.Ω) : ∃ τ : ℕ → X.Ω, τ 1 = x ∧ τ 0 = 1 ∧ ∀ m ≠ 0, ∀ n, τ (n * m) ^ m = τ n := by
  choose r hr using fun (k : ℕ) (y : X.Ω) => IsAlgClosed.exists_pow_nat_eq y k.succ_pos
  let u : ℕ → X.Ω := Nat.rec x r
  have a n j : u (n + j) ^ (n + 1).ascFactorial j = u n := by
    induction j with
    | zero => simp
    | succ j i => rw [Nat.ascFactorial_succ, pow_mul, add_right_comm]; exact (congrArg (· ^ _) (hr _ _)).trans i
  refine ⟨fun n => if n = 0 then 1 else u n ^ (n - 1).factorial, hr 0 x, rfl, fun m m0 n => ?_⟩
  by_cases n0 : n = 0
  · simp [n0]
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right n m0.bot_lt)
  simp only [n0, mul_ne_zero n0 m0, if_false]
  rw [← a n j, ← e, ← pow_mul, ← pow_mul]
  refine congrArg _ (mul_left_cancel₀ n0 ?_)
  rw [mul_left_comm n (Nat.ascFactorial _ _), Nat.mul_factorial_pred n0, mul_comm _ n.factorial, Nat.factorial_mul_ascFactorial, ← e, ← Nat.mul_factorial_pred (mul_ne_zero n0 m0)]
  ring
end ProPGrothendieck.CurvesOverTowers
