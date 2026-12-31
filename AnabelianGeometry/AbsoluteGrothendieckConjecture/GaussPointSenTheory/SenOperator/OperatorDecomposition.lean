import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LeibnizRule

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Op5

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem radiusDerivativeData_trivial_cocycle (D : radiusDerivativeData Y a H U c Th E) :
    radiusDerivativeData Y a H (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))) c E E where
  hR := one_pos
  hY := D.hY
  hι := D.hι
  hc0 := D.hc0
  hc1 := D.hc1
  hmul := D.hmul
  h1 := D.h1
  hU := fun σ v hv i => by
    rw [cocyclePadicComplexCoeff_one]
    unfold cocycleTwistedAction
    rw [Matrix.one_mulVec]
    exact D.h1 σ _ (hv i)
  hχ := D.hχ
  hχne := D.hχne
  hTh := D.hE
  hE := D.hE
  dTh := D.dE
  dE := D.dE

theorem cocycleTwistedAction_trivial_cocycle (σ : padicInertiaSubgroup p) (f : (MvPowerSeries (Fin g) ℂ_[p])) :
    cocycleTwistedAction Y (cocyclePadicComplexCoeff (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g)))) σ (fun _ => f) =
      fun _ => Y σ f := by
  rw [cocyclePadicComplexCoeff_one]; unfold cocycleTwistedAction; rw [Matrix.one_mulVec]

theorem vectorGaussNorm_fin_one_zero₂ (r : ℝ) : vectorGaussNorm r (fun _ : Fin 1 => (0 : (MvPowerSeries (Fin g) ℂ_[p]))) = 0 := by
  rw [vectorGaussNorm_fin_one]
  have := gaussNorm_equalRadius_C (g := g) (r := r) (p := p) 0
  rwa [map_zero, norm_zero] at this


variable {Ed : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]}

def senOperatorMatrix (c : ℂ_[p]) (Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]) :
    Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]) :=
  fun i j => seriesOperatorOfMatrix c Th (Pi.single j 1) i

theorem pi_single_one_mem_tateAlgebraEqualRadius (j : Fin R) (i : Fin R) :
    (Pi.single j (1 : (MvPowerSeries (Fin g) ℂ_[p])) : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ := by
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
  · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _

theorem senOperatorMatrix_mem (D : radiusDerivativeData Y a H U c Th E) (i j : Fin R) :
    senOperatorMatrix c Th i j ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (senOperatorMatrix c Th i j) ≤ matrixSupNorm Th := by
  obtain ⟨h1, h2⟩ := opS_mem' D (fun i => pi_single_one_mem_tateAlgebraEqualRadius (g := g) (c := c) j i)
  refine ⟨h1 i, (polyradiusGaussNorm_le_vectorGaussNorm₂ _ i).trans (h2.trans ?_)⟩
  refine mul_le_of_le_one_right (matrixSupNorm_nonneg _) (vectorGaussNorm_le_of_forall_le₂ zero_le_one fun k => ?_)
  by_cases hkj : k = j
  · subst hkj; rw [Pi.single_eq_same, ← map_one C, gaussNorm_equalRadius_C, norm_one]
  · rw [Pi.single_eq_of_ne hkj, ← map_zero C, gaussNorm_equalRadius_C, norm_zero]; exact zero_le_one

theorem eq_sum_C_one_mul_mul_pi_single (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) :
    v = fun i => ∑ j, C (1 : ℂ_[p]) * (v j * (Pi.single j (1 : (MvPowerSeries (Fin g) ℂ_[p])) : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) i) := by
  funext i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sum_mul_pi_single_one_powerSeries (f : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) (i : Fin R) :
    ∑ j, f j * (Pi.single j (1 : (MvPowerSeries (Fin g) ℂ_[p])) : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) i = f i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h


theorem seriesOperatorOfMatrix_eq_add_senOperatorMatrix_mulVec (D : radiusDerivativeData Y a H U c Th E)
    (hEe : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, functionDerivative c E f = Ed f) (v : Fin R → MvPowerSeries (Fin g) ℂ_[p])
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    seriesOperatorOfMatrix c Th v = fun i => Ed (v i) + (senOperatorMatrix c Th).mulVec v i := by
  have hmem : ∀ j i, v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ :=
    fun j i => Subring.mul_mem _ (hv j) (pi_single_one_mem_tateAlgebraEqualRadius j i)
  have h1 : seriesOperatorOfMatrix c Th v = fun i => ∑ j, C (1 : ℂ_[p]) *
      seriesOperatorOfMatrix c Th (fun i => v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i) i := by
    have e := seriesOperatorOfMatrix_comb c D.hc0 D.hTh (Finset.univ : Finset (Fin R)) (fun _ => (1 : ℂ_[p]))
      (fun j (i : Fin R) => v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i) hmem
    rw [← eq_sum_C_one_mul_mul_pi_single v] at e
    exact e
  rw [h1]
  funext i
  have hA : ∀ j, seriesOperatorOfMatrix c Th (fun i => v j * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i) i =
      functionDerivative c E (v j) * (Pi.single j (1 : MvPowerSeries (Fin g) ℂ_[p]) : Fin R → MvPowerSeries (Fin g) ℂ_[p]) i +
        v j * seriesOperatorOfMatrix c Th (Pi.single j 1) i :=
    fun j => congrFun (seriesOperatorOfMatrix_mul_leibniz D (v j) (hv j) _ (fun i => pi_single_one_mem_tateAlgebraEqualRadius j i)) i
  simp only [hA, map_one, one_mul]
  rw [Finset.sum_add_distrib, sum_mul_pi_single_one_powerSeries (fun j => functionDerivative c E (v j)) i, hEe _ (hv i)]
  congr 1
  simp only [Matrix.mulVec, dotProduct, senOperatorMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem isSenOperatorAtRadius_senOperatorMatrix (D : radiusDerivativeData Y a H U c Th E)
    (hEe : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖, functionDerivative c E f = Ed f) :
    isSenOperatorAtRadius Y Ed ‖c‖ H (cocyclePadicComplexCoeff U) (senOperatorMatrix c Th) := by
  refine ⟨fun v w hvw => ?_, fun v hv ε hε => ?_⟩
  · rw [eq_seriesOperatorOfMatrix_of_hasSenDerivative D.hR D.hY D.hι D.hc0 D.hc1 D.dTh hvw, seriesOperatorOfMatrix_eq_add_senOperatorMatrix_mulVec D hEe v hvw.1]
  · obtain ⟨k, b, u, -, hP, hlt⟩ := dense_span_hasSenDerivative_vectors D.hR D.hY D.hι D.hc0 D.hc1 D.dTh v hv ε hε
    exact ⟨k, b, u, hP, hlt⟩

end Op5

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
