import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.GenericStep

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Pi

variable {dd ee : ℕ} {R : ℕ} {ι : Type} {r : ℝ}
  (π : (Fin R → padicComplexPowerSeries p (dd + 1 + ee)) → ι → ℂ_[p])
  (hadd : ∀ v v', (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      (∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) → π (v + v') = π v + π v')
  (hsmul : ∀ (a : ℂ_[p]) v, (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) →
      π (fun i => MvPowerSeries.C a * v i) = a • π v)

include hadd in
theorem a_pi_sub (v v' : Fin R → padicComplexPowerSeries p (dd + 1 + ee)) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r)
    (hv' : ∀ i, v' i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) : π (v - v') = π v - π v' := by
  have h := hadd (v - v') v' (fun i => sub_mem (hv i) (hv' i)) hv'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

include hsmul in
theorem a_pi_zero : π 0 = 0 := by
  have h := hsmul 0 0 (fun _ => zero_mem _)
  rw [zero_smul] at h
  rw [← h]
  congr 1
  funext i
  simp

include hadd hsmul in
theorem a_pi_sum {κ : Type*} (s : Finset κ) (a : κ → ℂ_[p]) (u : κ → Fin R → padicComplexPowerSeries p (dd + 1 + ee))
    (hu : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] (dd + 1 + ee) r) :
    π (fun i => ∑ l ∈ s, MvPowerSeries.C (a l) * u l i) = ∑ l ∈ s, a l • π (u l) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact a_pi_zero π hsmul
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    have e : (fun i => MvPowerSeries.C (a l) * u l i + ∑ x ∈ s, MvPowerSeries.C (a x) * u x i) =
        (fun i => MvPowerSeries.C (a l) * u l i) + fun i => ∑ x ∈ s, MvPowerSeries.C (a x) * u x i :=
      rfl
    rw [e, hadd _ _ (fun i => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (hu l i))
      (fun i => Subring.sum_mem _ fun x _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hu x i)), hsmul _ _ (hu l), ih]

end Pi

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
