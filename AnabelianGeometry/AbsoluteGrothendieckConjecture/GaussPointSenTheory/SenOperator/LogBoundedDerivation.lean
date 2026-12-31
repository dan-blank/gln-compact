import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmMatrix

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d e : ℕ}
  {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def derivationCoeffSeries (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (i : Fin (d + 1 + e)) : padicComplexPowerSeries p (d + 1 + e) :=
  ∑ j, C (c j (Pi.single i 1)) * th j

def senDerivation (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) :
    Derivation ℂ_[p] (padicComplexPowerSeries p (d + 1 + e)) (padicComplexPowerSeries p (d + 1 + e)) :=
  ∑ i, ((1 + X i) * derivationCoeffSeries c th i) • pderiv (R := ℂ_[p]) i

theorem derivation_finset_sum_apply {h : ℕ} {ι : Type*} (s : Finset ι)
    (D : ι → Derivation ℂ_[p] (padicComplexPowerSeries p h) (padicComplexPowerSeries p h)) (f : padicComplexPowerSeries p h) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem senOperatorE_eq_senDerivation (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th f = senDerivation c th f := by
  rw [senDerivation, derivation_finset_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, senDerivation₂, derivationCoeffSeries]

theorem senOperatorE_add (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f + f') = senDerivation₂ p d e c th f + senDerivation₂ p d e c th f' := by
  rw [senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, map_add]

theorem senOperatorE_leibniz (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (f f' : padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (f * f') = senDerivation₂ p d e c th f * f' + f * senDerivation₂ p d e c th f' := by
  rw [senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, senOperatorE_eq_senDerivation, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem senOperatorE_C (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a : ℂ_[p]) :
    senDerivation₂ p d e c th (C a) = 0 := by
  rw [senOperatorE_eq_senDerivation, show (C a : padicComplexPowerSeries p (d + 1 + e)) = algebraMap ℂ_[p] _ a from rfl,
    Derivation.map_algebraMap]

theorem senOperatorE_C_mul (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (a : ℂ_[p])
    (f : padicComplexPowerSeries p (d + 1 + e)) : senDerivation₂ p d e c th (C a * f) = C a * senDerivation₂ p d e c th f := by
  rw [senOperatorE_leibniz, senOperatorE_C, zero_mul, zero_add]

theorem senOperatorE_sum (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) {ι : Type*} (s : Finset ι)
    (f : ι → padicComplexPowerSeries p (d + 1 + e)) :
    senDerivation₂ p d e c th (∑ i ∈ s, f i) = ∑ i ∈ s, senDerivation₂ p d e c th (f i) := by
  rw [senOperatorE_eq_senDerivation, map_sum]
  simp_rw [senOperatorE_eq_senDerivation]

theorem senOperatorE_log (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (k : Fin (d + 1 + e)) :
    senDerivation₂ p d e c th (logOneAddX₂ p k) = derivationCoeffSeries c th k := by
  rw [senDerivation₂, Finset.sum_eq_single k]
  · rw [mul_comm (1 + X k), mul_assoc, one_add_X_mul_pderiv_log_self, mul_one, derivationCoeffSeries]
  · intro i _ hik
    rw [pderiv_log_one_add_X_of_ne k i hik, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem natAdd_ne_castAdd₂ (j : Fin (d + 1)) (l : Fin e) :
    (Fin.natAdd (d + 1) l : Fin (d + 1 + e)) ≠ Fin.castAdd e j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

theorem polyradiusGaussNorm_sum_le {h : ℕ} {r : ℝ} (hr0 : 0 < r) {ι : Type*} (s : Finset ι)
    (F : ι → padicComplexPowerSeries p h) (hF : ∀ i, F i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    polyradiusGaussNorm (fun _ : Fin h => r) (∑ i ∈ s, F i) ≤
      ∑ i ∈ s, polyradiusGaussNorm (fun _ : Fin h => r) (F i) := by
  classical
  have hnorm := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] h).1 (fun _ => r) (fun _ => hr0)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact le_of_eq ((hnorm.1 0 (zero_mem _)).2.2 rfl)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∑ i ∈ s, F i ∈ tateAlgebraEqualRadius ℂ_[p] h r := sum_mem fun i _ => hF i
    refine (hnorm.2.1 _ (hF a) _ hs).trans ?_
    have h1 := (hnorm.1 _ (hF a)).1
    have h2 := (hnorm.1 _ hs).1
    refine max_le (by linarith) (by linarith)

theorem one_add_X_mem_tateAlgebra {h : ℕ} (r : ℝ) (i : Fin h) :
    (1 + X i : padicComplexPowerSeries p h) ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  refine Subring.add_mem _ (Subring.one_mem _) ?_
  rw [MvPowerSeries.X_def]
  exact MvPowerSeries.isRestricted_monomial _ _ _

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
