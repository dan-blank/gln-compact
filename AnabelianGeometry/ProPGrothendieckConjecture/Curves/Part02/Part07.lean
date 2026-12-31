import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
theorem c3_per {M : Type} [AddCommGroup M] {f : ℕ → M} {q : ℕ} (h : ∀ j, f (q + j) = f j) (n : ℕ) : ∑ j ∈ Finset.range q, f (j + n) = ∑ j ∈ Finset.range q, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (Finset.sum_range_succ' (fun j => f (j + n)) q).symm.trans (Finset.sum_range_succ _ q)
    rw [h, zero_add, add_left_inj, ih] at this
    exact .trans (Finset.sum_congr rfl fun j _ => by rw [add_right_comm, add_assoc]) this
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {W : ValuationSubring T.KK} {s y : T.KK} {I : Subgroup Y.Q} {R : Subring T.KK}
  {a u : T.KK} {k : ℕ} {ξ : Qb p} {T₀ : Y.Q} (z : IsPrimitiveRoot ξ (p ^ k)) (hu : ∀ d, ∃ n : ℕ, T.af d u = ξ ^ n • u) (t0 : T₀ ∈ I) (t1 : T.af T₀ u = ξ • u)
include t1 in
theorem act_generator_pow_eq_pow_smul₂ (j : ℕ) : T.af (T₀ ^ j) u = ξ ^ j • u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, map_mul, RingAut.mul_apply, t1, fieldAction_smul, ih, smul_smul, pow_succ']
include z hu t0 t1
theorem trace_sum_fixed (f : ∀ d ∈ I, T.af d u = u → T.af d a = a) : ∀ d ∈ I, T.af d (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) a) = ∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) a := fun d o => by
  have key : ∀ d ∈ I, ∀ e ∈ I, T.af d u = T.af e u → T.af d a = T.af e a := fun d o e o' h => by
    have := f _ (mul_mem (inv_mem o') o) (by rw [map_mul, RingAut.mul_apply, h, map_inv]; exact (T.af e).symm_apply_apply u)
    rw [← congrArg (T.af e) this, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  obtain ⟨n, e⟩ := hu d
  rw [map_sum]
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) (c3_per (f := fun j => T.af (T₀ ^ j) a) (fun j => key _ (pow_mem t0 _) _ (pow_mem t0 _) (by rw [act_generator_pow_eq_pow_smul₂ t1, act_generator_pow_eq_pow_smul₂ t1, pow_add, z.pow_eq_one, one_mul])) n)
  rw [← RingAut.mul_apply, ← map_mul]
  exact key _ (mul_mem o (pow_mem t0 _)) _ (pow_mem t0 _) (by rw [map_mul, RingAut.mul_apply, act_generator_pow_eq_pow_smul₂ t1, act_generator_pow_eq_pow_smul₂ t1, fieldAction_smul, e, smul_smul, pow_add])
omit hu t0 in
theorem c3_dec (u0 : u ≠ 0) : ∑ i ∈ Finset.range (p ^ k), (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) (a * u ^ i)) * u⁻¹ ^ i = (p ^ k : ℕ) * a := by
  have e : ∀ i j, T.af (T₀ ^ j) (a * u ^ i) * u⁻¹ ^ i = (ξ ^ j) ^ i • T.af (T₀ ^ j) a := fun i j => by
    rw [map_mul, map_pow (T.af _), act_generator_pow_eq_pow_smul₂ t1, smul_pow, mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_pow, mul_inv_cancel₀ u0, one_pow, mul_one]
  simp only [Finset.sum_mul, e]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos hp.out.pos k)) fun j m o => ?_]
  · simp
  rw [← Finset.sum_smul, geom_sum_eq (z.pow_ne_one_of_pos_of_lt o (Finset.mem_range.1 m)), pow_right_comm, z.pow_eq_one, one_pow, sub_self, zero_div, zero_smul]
theorem c3S.sr (H : c3S T v D x W s y I R) (m : u ∈ R) (m' : u⁻¹ ∈ R) (u0 : u ≠ 0) (U : c3U T D W s y (u ^ p ^ k - 1)) (h : a ∈ R) (f : ∀ d ∈ I, T.af d u = u → T.af d a = a) :
    ∃ (K : IntermediateField ℚ_[p] (Qb p)) (G : Set T.KK), FiniteDimensional ℚ_[p] K ∧ a ∈ G ∧ G ⊆ fractionsUnitDenominatorAt W R ∧ isClosedUnderDivisionWithRemainder (u - 1) (K : Set (Qb p)) G := by
  choose K G fd mG le g using fun i : Finset.range (p ^ k) => H.ser U (sum_mem fun j _ => H.st (T₀ ^ j) (mul_mem h (pow_mem m i.1))) (trace_sum_fixed z hu t0 t1 fun d o e => by rw [map_mul, map_pow, e, f d o e])
  let E := (⋃ i, G i) ∪ (algebraMap (Qb p) T.KK '' (⨆ i, K i : IntermediateField ℚ_[p] (Qb p)) ∪ {u, u⁻¹})
  have e1 : u ∈ Subring.closure E := Subring.subset_closure (.inr (.inr (.inl rfl)))
  have e2 : u⁻¹ ∈ Subring.closure E := Subring.subset_closure (.inr (.inr (.inr rfl)))
  have e3 : ∀ i, ∀ b ∈ G i, b ∈ Subring.closure E := fun i b o => Subring.subset_closure (.inl (Set.mem_iUnion.2 ⟨i, o⟩))
  refine ⟨⨆ i, K i, Subring.closure E, inferInstance, ?_, Subring.closure_le.2 ?_, c3_cl (⨆ i, K i).toSubfield (fun c o => .inr (.inl ⟨c, o, rfl⟩)) ?_⟩
  · have := mul_mem (Subring.subset_closure (s := E) (.inr (.inl ⟨_, inv_mem (natCast_mem _ (p ^ k)), rfl⟩))) (sum_mem (t := Finset.range (p ^ k))
      (f := fun i => (∑ j ∈ Finset.range (p ^ k), T.af (T₀ ^ j) (a * u ^ i)) * u⁻¹ ^ i) fun i o => mul_mem (e3 _ _ (mG ⟨i, o⟩)) (pow_mem e2 i))
    rwa [c3_dec z t1 u0, ← map_natCast (algebraMap (Qb p) T.KK), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero k hp.out.ne_zero)), map_one, one_mul] at this
  · rintro b (o | ⟨c, -, rfl⟩ | rfl | rfl)
    exacts [let ⟨i, o⟩ := Set.mem_iUnion.1 o; le i o, mem_fractionsUnitDenominatorAt_of_mem (H.cR c), mem_fractionsUnitDenominatorAt_of_mem m, mem_fractionsUnitDenominatorAt_of_mem m']
  · rintro b (o | ⟨c, o, rfl⟩ | o | o)
    · obtain ⟨i, o⟩ := Set.mem_iUnion.1 o
      obtain ⟨c, mc, b', mb, e⟩ := g i b o
      exact ⟨c, le_iSup K i mc, _, mul_mem (sum_mem (t := Finset.range (p ^ k)) fun j _ => pow_mem e1 j) (e3 i b' mb), by rw [← mul_assoc, mul_geom_sum, ← e]⟩
    · exact ⟨c, o, 0, zero_mem _, by simp⟩
    · exact ⟨1, one_mem _, 1, one_mem _, by simp [o]⟩
    · exact ⟨1, one_mem _, _, neg_mem e2, by rw [o, map_one, mul_neg, sub_mul, mul_inv_cancel₀ u0]; ring⟩
end ProPGrothendieck.CurveTowers.C
