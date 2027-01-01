import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.FreeLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q']
def discCharacterOfContinuousMul (f : Q → ℂ_[p]) (c : Continuous f) (o : f 1 = 1) (m : ∀ a b, f (a * b) = f a * f b) : CharacterSpace₂ p (⊤ : Subgroup Q) :=
  ⟨f, ⟨c.continuousOn, continuousOn_const, o, fun a _ b _ => ⟨m a b, by simp⟩⟩, fun _ h => absurd trivial h⟩
theorem t8_c (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : Continuous ψ.1 := continuousOn_univ.1 ψ.2.1.1
theorem t8_o (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : ψ.1 1 = 1 := ψ.2.1.2.2.1
theorem t8_m (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) (a b) : ψ.1 (a * b) = ψ.1 a * ψ.1 b := (ψ.2.1.2.2.2 a trivial b trivial).1
theorem t8_z {l : Q → ℂ_[p]} (c : Continuous l) (m : ∀ a b, l (a * b) = l a + l b) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l := ⟨continuousOn_const, c.continuousOn, rfl, fun a _ b _ => ⟨by simp, by simp [m]⟩⟩
theorem t8_pull (P : CharacterSpace₂ p (⊤ : Subgroup Q') → CharacterSpace₂ p (⊤ : Subgroup Q)) (ε : Q → Q') (c : Q → ℂ_[p]) (m : ℕ) (hc : ∀ u, c u ^ p ^ m = 1) (hP : ∀ ψ u, (P ψ).1 u = c u * ψ.1 (ε u))
    (hb : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ ε)) {φ} (h : φ ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q)) : φ ∘ P ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q') := Algebra.subset_adjoin fun l hl => by
  have p1 := rw_p1 (p := p)
  obtain ⟨c0, w⟩ := wt_zero_of_mem_la (l := l ∘ ε) ⟨hb l hl.1, fun u _ => hl.2 _ trivial⟩ h
  refine growth_of_character_sum_bound c0 fun n => ?_
  obtain ⟨s, a, f, R, M, r, b, w⟩ := w (n + m)
  have q : (p : ℝ) ^ n ≤ p ^ (n + m) := pow_le_pow_right₀ p1.le (Nat.le_add_right _ _)
  refine ⟨Fin s, inferInstance, fun k => ⟨ε (a k), trivial⟩, fun k => c (a k) • f k, fun k => overconvergent_of_bound (series_bounded_smul _ (b k)) (q.trans_lt r), fun z ψ o => ?_⟩
  have e : ‖(p : ℂ_[p]) ^ (n + 2) * z‖ < (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_pow, mp_norm_p]
    refine (mul_le_mul_of_nonneg_left o.1 (by positivity)).trans_lt ?_
    rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul, pow_two]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ p1)
  obtain ⟨e1, e2⟩ := w z (P ψ) ⟨o.1.trans q, fun u _ => by
    have k := map_pow_and_exp_pow_of_isBoundedHom hl e (u := ε u) trivial (p ^ m)
    rw [hP, mul_pow, add_right_comm, pow_add p, mul_comm (p ^ _), pow_mul, hc, one_pow, one_mul, mul_comm (p ^ m), pow_mul, o.2 _ trivial, k.2, k.1]
    congr 1
    push_cast
    simp only [Function.comp]
    ring⟩
  refine ⟨e1.trans (Finset.sum_congr rfl fun k _ => ?_), by simpa using e2⟩
  rw [hP, mp_smul]; ring
end ProPGrothendieck.HyperbolicCurves
