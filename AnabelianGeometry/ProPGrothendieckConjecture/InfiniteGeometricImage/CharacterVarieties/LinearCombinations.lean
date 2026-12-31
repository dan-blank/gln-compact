import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part03

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {B : Submodule ℤ_[p] (Fin h → ℤ_[p])} {ev ev' : padicIntMvPowerSeries p h →+* ℂ_[p]}
theorem mem_of_smul_mem_of_saturated (s : IsPSaturated B) {c : ℤ_[p]} (n : c ≠ 0) {a} (m : c • a ∈ B) : a ∈ B := by
  rw [PadicInt.unitCoeff_spec n, mul_smul, ← Units.smul_def, B.smul_mem_iff'] at m
  generalize c.valuation = k at m
  induction k with
  | zero => simpa using m
  | succ k i => exact i (s _ (by rwa [pow_succ', mul_smul] at m))
theorem ev_th_smul_eq_of_ev_th_eq (c : Continuous ev) (c' : Continuous ev') {a a' : Fin h → ℤ_[p]} (e : ev' (th p a') = ev (th p a)) (r : ℤ_[p]) : ev' (th p (r • a')) = ev (th p (r • a)) :=
  PadicInt.denseRange_natCast.induction_on r (isClosed_eq (c'.comp (continuous_th.comp (by fun_prop))) (c.comp (continuous_th.comp (by fun_prop)))) fun n => by simp only [Nat.cast_smul_eq_nsmul, groupElement_nsmul, map_pow, e]
theorem fb_span_singleton_of_ev_th_eq (c : Continuous ev) (t : Tq ev') {b} (e : ev' (th p b) = ev (th p b)) : IsTorsionPointOnFlat ev (ℤ_[p] ∙ b) ev' := ⟨t, fun _ m => (mem_span_singleton.1 m).elim fun r q => q ▸ ev_th_smul_eq_of_ev_th_eq c t.choose_spec.1 e r⟩
theorem ev_th_prime_pow_smul (N : ℕ) (b) : ev (th p ((p : ℤ_[p]) ^ N • b)) = ev (th p b) ^ p ^ N := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, groupElement_nsmul, map_pow]
theorem level_mono_of_le {n m : ℕ} (l : IsPointOfLevel ev n) (le : n ≤ m) : IsPointOfLevel ev m := ⟨l.1, fun a => by rw [← Nat.add_sub_cancel' le, pow_add, pow_mul, l.2, one_pow]⟩
variable {g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])} {σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h} {ι : ℂ_[p] →+* ℂ} {Q : ℚ}
variable {e e' : (padicIntMvPowerSeries p h →+* ℂ_[p]) → ℂ_[p]}
end ProPGrothendieck.CharacterVariety
