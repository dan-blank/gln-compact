import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthThree.HigherOrderDivision.DerivationOnProducts
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FourierInversion

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem eval_derivWord_sum_eq_fibre_sum {h k : ℕ} {ι : Type*} [Fintype ι] (β : ι → Fin h → ℕ)
    (g : ι → MvPowerSeries (Fin h) ℂ_[p]) (hg : ∀ t, g t ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k))
    (w : List (Fin h)) (hβ : ∀ t, ∑ m, β t m = w.length) {z : Fin h → ℂ_[p]}
    (hz : isLevelTorsionPoint p k z) :
    evalCpPowerSeries p z (invariantDerivationWord p w (∑ t, torsionIdealGenPow p k (β t) * g t)) =
      (wordFallingFactorial (letterMultiplicity w) w : ℂ_[p]) * ((p ^ k : ℕ) : ℂ_[p]) ^ w.length *
        ∑ t ∈ Finset.univ.filter (fun t => β t = letterMultiplicity w), evalCpPowerSeries p z (g t) := by
  have hρ := rho_radius_pos p k
  have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
  rw [invariantDerivationWord_sum, evalCpPowerSeries_finset_sum p hzn _ _ fun t _ =>
    invariantDerivationWord_mem p hρ w (mul_mem (torsionIdealGenPow_mem p k _ _) (hg t))]
  simp only [fun t => eval_invariantDerivationWord_torsionIdealGenPow_mul p (β t) (hg t) w (hβ t).symm hz]
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : β t = letterMultiplicity w
  · rw [if_pos ht.symm, if_pos ht, ht]
  · rw [if_neg (Ne.symm ht), if_neg ht, mul_zero]

theorem vanishesToOrderAtTorsion_mono {h k j j' : ℕ} (hj : j' ≤ j) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : vanishesToOrderAtTorsion p k j f) : vanishesToOrderAtTorsion p k j' f :=
  fun w hw => hf w (lt_of_lt_of_le hw hj)

theorem torsionIdealGenPow_add_single {h : ℕ} (k : ℕ) (α : Fin h → ℕ) (i : Fin h) :
    torsionIdealGenPow p k (α + (Pi.single i 1 : Fin h → ℕ)) = torsionIdealGenPow p k α * torsionIdealGen p k i := by
  unfold torsionIdealGenPow
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun m _ hm => by simp [hm])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

def exponentFibreSum {h : ℕ} {ι : Type*} [Fintype ι] (β : ι → Fin h → ℕ)
    (g : ι → MvPowerSeries (Fin h) ℂ_[p]) (α : Fin h → ℕ) : MvPowerSeries (Fin h) ℂ_[p] :=
  ∑ t ∈ Finset.univ.filter (fun t => β t = α), g t

theorem Ideal_thm : vanishingOrderIdealDecomp p := by
  intro h k j
  induction j with
  | zero =>
    intro f hf _
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => f, fun _ => by simp,
      fun _ => ⟨hf, by simp⟩, ?_⟩
    simp [torsionIdealGenPow]
  | succ j ih =>
    intro f hf hvan
    classical
    have hρ := rho_radius_pos p k
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have hG0 : 0 ≤ polyradiusGaussNorm (fun _ => torsionPointRadius p k) f :=
      MvPowerSeries.gaussNorm_nonneg _ _ _ fun _ => norm_nonneg _
    obtain ⟨ι, _, β, g, hβ, hg, hfeq⟩ := ih f hf (vanishesToOrderAtTorsion_mono p (Nat.le_succ j) hvan)
    set A := Finset.univ.image β with hA
    have hGm : ∀ α, exponentFibreSum p β g α ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) (exponentFibreSum p β g α) ≤
          (p : ℝ) ^ j * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f :=
      fun α => sum_mem_and_polyradiusGaussNorm_sum_le p hρ _ _ (by positivity) fun t _ => hg t
    have hfG : f = ∑ α ∈ A, torsionIdealGenPow p k α * exponentFibreSum p β g α := by
      rw [hfeq]
      unfold exponentFibreSum
      simp only [Finset.mul_sum]
      have e : ∀ α ∈ A, ∑ t ∈ Finset.univ.filter (fun t => β t = α),
          torsionIdealGenPow p k α * g t = ∑ t ∈ Finset.univ.filter (fun t => β t = α),
          torsionIdealGenPow p k (β t) * g t := fun α _ => Finset.sum_congr rfl fun t ht => by
        rw [(Finset.mem_filter.1 ht).2]
      rw [Finset.sum_congr rfl e, Finset.sum_fiberwise_of_maps_to fun t _ =>
        Finset.mem_image_of_mem β (Finset.mem_univ t)]
    have hGvan : ∀ α ∈ A, ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z →
        evalCpPowerSeries p z (exponentFibreSum p β g α) = 0 := by
      intro α hα z hz
      have hzn : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => norm_torsion_point_le_rho p (hz m)
      obtain ⟨t0, _, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨w, hw⟩ := exists_letterMultiplicity_eq _ (β t0) rfl
      have hlen : w.length = j := by rw [← letterMultiplicity_sum, hw, hβ t0]
      have h0 := hvan w (by omega) z hz
      rw [hfeq, eval_derivWord_sum_eq_fibre_sum p β g (fun t => (hg t).1) w (fun t => by rw [hβ t, hlen]) hz,
        hw] at h0
      have hff : (wordFallingFactorial (β t0) w : ℂ_[p]) ≠ 0 :=
        Nat.cast_ne_zero.2 ((wordFallingFactorial_ne_zero (β t0) w).2 (le_of_eq hw))
      have hN : ((p ^ k : ℕ) : ℂ_[p]) ^ w.length ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (pow_pos (Fact.out : p.Prime).pos k).ne')
      unfold exponentFibreSum
      rw [evalCpPowerSeries_finset_sum p hzn _ _ fun t _ => (hg t).1]
      exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hff hN)
    have hdiv : ∀ α ∈ A, ∃ q : Fin h → MvPowerSeries (Fin h) ℂ_[p],
        (∀ i, q i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
          polyradiusGaussNorm (fun _ => torsionPointRadius p k) (q i) ≤
            p * polyradiusGaussNorm (fun _ => torsionPointRadius p k) (exponentFibreSum p β g α)) ∧
        exponentFibreSum p β g α = ∑ i, torsionIdealGen p k i * q i :=
      fun α hα => exists_eq_sum_torsionIdealGen_mul p (hGm α).1 (hGvan α hα)
    choose q hq hqeq using hdiv
    refine ⟨{α // α ∈ A} × Fin h, inferInstance,
      fun x => x.1.1 + (Pi.single x.2 1 : Fin h → ℕ), fun x => q x.1.1 x.1.2 x.2, ?_, ?_, ?_⟩
    · rintro ⟨⟨α, hα⟩, i⟩
      obtain ⟨t0, _, rfl⟩ := Finset.mem_image.1 hα
      simp only [Pi.add_apply, Finset.sum_add_distrib, hβ t0]
      rw [Finset.sum_pi_single']
      simp
    · rintro ⟨⟨α, hα⟩, i⟩
      refine ⟨(hq α hα i).1, (hq α hα i).2.trans ?_⟩
      rw [pow_succ, mul_comm ((p : ℝ) ^ j) (p : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hGm α).2 hp0
    · calc f = ∑ α ∈ A, torsionIdealGenPow p k α * exponentFibreSum p β g α := hfG
        _ = ∑ a : {α // α ∈ A}, torsionIdealGenPow p k a.1 * exponentFibreSum p β g a.1 :=
            (Finset.sum_coe_sort A _).symm
        _ = ∑ a : {α // α ∈ A}, ∑ i, torsionIdealGenPow p k (a.1 + (Pi.single i 1 : Fin h → ℕ)) *
              q a.1 a.2 i := Finset.sum_congr rfl fun a _ => by
            rw [hqeq a.1 a.2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [torsionIdealGenPow_add_single]
            ring
        _ = _ := (Fintype.sum_prod_type (fun x : {α // α ∈ A} × Fin h =>
            torsionIdealGenPow p k (x.1.1 + (Pi.single x.2 1 : Fin h → ℕ)) * q x.1.1 x.1.2 x.2)).symm

end

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision
