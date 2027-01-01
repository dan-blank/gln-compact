import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem isLocallyConstant_toZModPow₅ (k : ℕ) : IsLocallyConstant (toZModPow (p := p) k) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-k : ℤ))] with y h
  rwa [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
theorem exists_continuous_padicInt_of_compatible {X : Type} [TopologicalSpace X] (c : ∀ k, X → ZMod (p ^ k)) (l : ∀ k, IsLocallyConstant (c k)) (h : ∀ k x, ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) (c (k + 1) x) = c k x) :
    ∃ Φ : X → ℤ_[p], Continuous Φ ∧ ∀ k x, toZModPow k (Φ x) = c k x := by
  have d : ∀ x i, (p : ℤ) ^ i ∣ (c (i + 1) x).cast - (c i x).cast := fun x i => by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_cast, ZMod.intCast_cast, ZMod.cast_id, ← h]; rfl
  obtain ⟨Φ, e⟩ : ∃ Φ : X → ℤ_[p], ∀ k x, toZModPow k (Φ x) = c k x := ⟨fun x => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (d x)), fun k x => (toZModPow_ofIntSeq_of_pow_dvd_sub _ p (d x) k).trans ((ZMod.intCast_cast _).trans (ZMod.cast_id _ _))⟩
  refine ⟨Φ, continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff'.2 fun ε h => ?_, e⟩
  obtain ⟨k, u⟩ := exists_pow_neg_lt p h
  filter_upwards [(l k).eventually_eq x] with y v
  refine lt_of_le_of_lt ?_ u
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker, map_sub, e, e, v, sub_self]
end ProPGrothendieck.AbsoluteGenusZero
