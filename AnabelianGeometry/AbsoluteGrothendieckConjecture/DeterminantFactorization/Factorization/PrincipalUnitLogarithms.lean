import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem push_add_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f g : padicIntMvPowerSeries p j) :
    push p y (f + g) = push p y f + push p y g := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, ← hR, map_add]
theorem push_sub_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f g : padicIntMvPowerSeries p j) :
    push p y (f - g) = push p y f - push p y g := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, ← hR, map_sub]
theorem push_mul_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f g : padicIntMvPowerSeries p j) :
    push p y (f * g) = push p y f * push p y g := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, ← hR, map_mul]
theorem push_smul_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (r : ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    push p y (r • f) = r • push p y f := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, ← hR, map_smul]
theorem push_apply_one_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) : push p y 1 = 1 := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, map_one]
theorem push_sum_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) {ι : Type} (s : Finset ι)
    (f : ι → padicIntMvPowerSeries p j) : push p y (∑ i ∈ s, f i) = ∑ i ∈ s, push p y (f i) := by
  obtain ⟨R, hR⟩ := (hPU.2 j h y).1
  rw [← hR, map_sum]
  exact Finset.sum_congr rfl fun i _ => hR _
theorem constantCoeff_push_of_rules (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Fin j → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    constantCoeff (push p y f) = constantCoeff f := ((hPU.2 j h y).2.2.2 f).1
theorem push_push_tw_of_mul_eq_smul (hPU : GroupRingSubstitutionRules p) {j h : ℕ} (y : Matrix (Fin j) (Fin h) ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p])
    (σ : padicInertiaSubgroup p) (hA : y * A = inertiaCyclotomicCharVal p σ • y) (f : padicIntMvPowerSeries p j) :
    push p y (push p (tw p j σ) f) = push p A (push p y f) := by
  rw [(hPU.2 j h y).2.2.1, (hPU.2 h h A).2.2.1, hA, tw, Matrix.smul_mul, Matrix.one_mul]
end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
