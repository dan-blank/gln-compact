import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.OperatorDecomposition

namespace AbsoluteGrothendieck.GaussPointSenTheory.SenOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

section Eig

variable {p : ℕ} [Fact p.Prime] {g : ℕ}
  (Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]) {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]}

theorem isSubstAction_map_mul (hY : isSubstAction Y a) (σ : padicInertiaSubgroup p) (f f' : (MvPowerSeries (Fin g) ℂ_[p])) :
    Y σ (f * f') = Y σ f * Y σ f' := by
  rw [hY σ, hY σ, hY σ]
  unfold semilinearSeriesAction
  rw [map_mul, subst_mul (hasSubst_of_constantCoeff_zero (PzC_const (rankOneBaseCp p).ι a σ))]

theorem isSubstAction_mem_tateAlgebraEqualRadius (hY : isSubstAction Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (σ : padicInertiaSubgroup p) (f : (MvPowerSeries (Fin g) ℂ_[p])) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    Y σ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  set U1 : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g) := fun _ => 1 with hU1
  have hv := scaledCoeffFamily_c0 c hc (f := fun _ : Fin 1 => f) (fun _ => hf)
  have e := twistedAction_sequenceToTateSeries Y hY U1 c hc σ (scaledCoeffFamily c (fun _ : Fin 1 => f))
  rw [sequenceToTateSeries_scaledCoeffFamily c hc, hU1, cocyclePadicComplexCoeff_one] at e
  have e2 : cocycleTwistedAction Y (fun _ => (1 : Matrix (Fin 1) (Fin 1) (MvPowerSeries (Fin g) ℂ_[p]))) σ (fun _ : Fin 1 => f) =
      fun _ => Y σ f := by
    unfold cocycleTwistedAction; rw [Matrix.one_mulVec]
  rw [e2] at e
  have := congrFun e 0
  rw [this]
  exact sequenceToTateSeries_mem c hc (vectorSupNorm_twistedSubstMatrix_action_le one_pos a U1 c hc0 hc1 σ hv).1 0

theorem cocycleTwistedAction_mem_tateAlgebraEqualRadius (hY : isSubstAction Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (σ : padicInertiaSubgroup p)
    (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) (i : Fin R) :
    cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ v i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hu := scaledCoeffFamily_c0 c hc hv
  have e := twistedAction_sequenceToTateSeries Y hY U c hc σ (scaledCoeffFamily c v)
  rw [sequenceToTateSeries_scaledCoeffFamily c hc] at e
  rw [e]
  exact sequenceToTateSeries_mem c hc (vectorSupNorm_twistedSubstMatrix_action_le hR a U c hc0 hc1 σ hu).1 i


end Eig

section ComA

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]}

theorem inertia_toRingHom_fixes_padicInt (σ : padicInertiaSubgroup p) (x : ℤ_[p]) :
    (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) ((rankOneBaseCp p).ι x) = (rankOneBaseCp p).ι x := by
  rw [MulSemiringAction.toRingHom_apply]
  exact AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x

theorem map_inertia_map_padicInt_series (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin g) ℤ_[p]) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
      (MvPowerSeries.map (rankOneBaseCp p).ι f) = MvPowerSeries.map (rankOneBaseCp p).ι f := by
  ext I
  rw [coeff_map, coeff_map, inertia_toRingHom_fixes_padicInt]

theorem substAction_map_eq_map_galoisSubst (hY : isSubstAction Y a) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p g) :
    Y σ (MvPowerSeries.map (rankOneBaseCp p).ι f) =
      MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubst p a σ f) := by
  rw [hY σ, semilinearSeriesAction, map_inertia_map_padicInt_series, galoisSubst,
    MvPowerSeries.map_subst (galoisSubstSeries_hasSubst a σ)]

theorem hasSubst_map_galoisSubstSeries₂ (σ : padicInertiaSubgroup p) :
    HasSubst (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a σ k)) :=
  hasSubst_of_constantCoeff_zero (PzC_const _ a σ)

def substActionRingHom (a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    (MvPowerSeries (Fin g) ℂ_[p]) →+* (MvPowerSeries (Fin g) ℂ_[p]) :=
  ((substAlgHom (R := ℂ_[p]) (hasSubst_map_galoisSubstSeries₂ (a := a) σ)).toRingHom).comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem substActionRingHom_apply (hY : isSubstAction Y a) (σ : padicInertiaSubgroup p) (f : (MvPowerSeries (Fin g) ℂ_[p])) :
    Y σ f = substActionRingHom a σ f := by
  rw [hY σ]
  unfold substActionRingHom semilinearSeriesAction
  rw [RingHom.comp_apply]
  exact (congrFun (coe_substAlgHom (hasSubst_map_galoisSubstSeries₂ (a := a) σ)) _).symm

theorem galoisSubstSeries_one₂ (ha1 : a 1 = 1) (k : Fin g) : galoisSubstSeries p a 1 k = X k := by
  classical
  unfold galoisSubstSeries
  rw [ha1, Finset.prod_eq_single k]
  · rw [Matrix.one_apply_eq, padicBinomialPow_one_eq_one_add_X, add_sub_cancel_left]
  · intro j _ hjk
    rw [Matrix.one_apply_ne (Ne.symm hjk), padicBinomialPow_zero_eq_one]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem substAction_one (hY : isSubstAction Y a) (ha1 : a 1 = 1) (f : (MvPowerSeries (Fin g) ℂ_[p])) : Y 1 f = f := by
  rw [hY]
  unfold semilinearSeriesAction
  have e1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] 1) f = f := by
    ext I; simp [coeff_map]
  rw [e1]
  have e2 : (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a 1 k)) = X := by
    funext k; rw [galoisSubstSeries_one₂ ha1, map_X]
  rw [e2]
  exact congrFun subst_self f

theorem substAction_mulVec (hY : isSubstAction Y a) (σ : padicInertiaSubgroup p)
    (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p])) (x : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) :
    (fun i => Y σ (A.mulVec x i)) = (A.map (Y σ)).mulVec (fun i => Y σ (x i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, substActionRingHom_apply hY]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]

theorem cocyclePadicComplexCoeff_mul (hY : isSubstAction Y a) {H : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)}
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) :
    cocyclePadicComplexCoeff U (σ * τ) = cocyclePadicComplexCoeff U σ * (cocyclePadicComplexCoeff U τ).map (Y σ) := by
  unfold cocyclePadicComplexCoeff
  rw [hcoc σ hσ τ hτ]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, substAction_map_eq_map_galoisSubst hY]

theorem cocycleTwistedAction_sub (hY : isSubstAction Y a) (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (σ : padicInertiaSubgroup p) (v w : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) :
    cocycleTwistedAction Y U' σ (v - w) = cocycleTwistedAction Y U' σ v - cocycleTwistedAction Y U' σ w := by
  unfold cocycleTwistedAction
  rw [← Matrix.mulVec_sub]
  congr 1
  funext i
  rw [Pi.sub_apply, substActionRingHom_apply hY, map_sub, ← substActionRingHom_apply hY,
    ← substActionRingHom_apply hY]
  rfl

theorem substAction_C (hY : isSubstAction Y a) (σ : padicInertiaSubgroup p) (c : ℂ_[p]) :
    Y σ (C c) = C (σ • c) := by
  rw [hY]
  unfold semilinearSeriesAction
  rw [map_C, subst_C]
  rfl

theorem cocycleTwistedAction_C_mul (hY : isSubstAction Y a) (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) ℂ_[p]))
    (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (v : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) :
    cocycleTwistedAction Y U' σ (fun i => C c * v i) = fun i => C (σ • c) * cocycleTwistedAction Y U' σ v i := by
  unfold cocycleTwistedAction
  have e : (fun i => Y σ (C c * v i)) = (C (σ • c) : (MvPowerSeries (Fin g) ℂ_[p])) • fun i => Y σ (v i) := by
    funext i
    rw [substActionRingHom_apply hY, map_mul, ← substActionRingHom_apply hY, ← substActionRingHom_apply hY,
      substAction_C hY]
    rfl
  rw [e, Matrix.mulVec_smul]
  rfl

theorem vectorGaussNorm_cocycleTwistedAction_le (hR : 0 < R) (hY : isSubstAction Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) (σ : padicInertiaSubgroup p)
    (x : Fin R → (MvPowerSeries (Fin g) ℂ_[p])) (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    (∀ i, cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ x i ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (cocycleTwistedAction Y (cocyclePadicComplexCoeff U) σ x) ≤ vectorGaussNorm ‖c‖ x := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  refine ⟨fun i => cocycleTwistedAction_mem_tateAlgebraEqualRadius Y hY hc0 hc1 U σ x hx i, ?_⟩
  have hu := scaledCoeffFamily_c0 c hc hx
  have h1 := twistedAction_sequenceToTateSeries Y hY U c hc σ (scaledCoeffFamily c x)
  rw [sequenceToTateSeries_scaledCoeffFamily c hc] at h1
  obtain ⟨h2, h3⟩ := vectorSupNorm_twistedSubstMatrix_action_le hR a U c hc0 hc1 σ hu
  rw [h1, vectorGaussNorm_sequenceToTateSeries c hc h2]
  conv_rhs => rw [← sequenceToTateSeries_scaledCoeffFamily c hc x, vectorGaussNorm_sequenceToTateSeries c hc hu]
  exact h3

theorem gaussNorm_substAction_le (hY : isSubstAction Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (σ : padicInertiaSubgroup p) (f : (MvPowerSeries (Fin g) ℂ_[p])) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖) :
    Y σ f ∈ tateAlgebraEqualRadius ℂ_[p] g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin g => ‖c‖) (Y σ f) ≤ polyradiusGaussNorm (fun _ : Fin g => ‖c‖) f := by
  have h := vectorGaussNorm_cocycleTwistedAction_le one_pos hY hc0 hc1
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p g))) σ (fun _ => f) (fun _ => hf)
  rw [cocycleTwistedAction_trivial_cocycle, vectorGaussNorm_fin_one, vectorGaussNorm_fin_one] at h
  exact ⟨h.1 0, h.2⟩


end ComA

section ComB

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {g : ℕ}
  {Y : padicInertiaSubgroup p → MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p]} {a : padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p]} {H : Subgroup (padicInertiaSubgroup p)}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)} {c : ℂ_[p]}
  {Th : Fin R × (Fin g →₀ ℕ) → Fin R × (Fin g →₀ ℕ) → ℂ_[p]}
  {E : Fin 1 × (Fin g →₀ ℕ) → Fin 1 × (Fin g →₀ ℕ) → ℂ_[p]}

theorem inertia_smul_inv_padicInt (τ : padicInertiaSubgroup p) (x : ℤ_[p]) : τ • ((rankOneBaseCp p).ι x)⁻¹ = ((rankOneBaseCp p).ι x)⁻¹ := by
  show MulSemiringAction.toRingHom _ ℂ_[p] τ ((rankOneBaseCp p).ι x)⁻¹ = _
  rw [map_inv₀, MulSemiringAction.toRingHom_apply, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix]

theorem chi_inertia_conj₂ (τ σ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (τ⁻¹ * σ * τ) = inertiaCyclotomicCharVal p σ := by
  unfold inertiaCyclotomicCharVal
  congr 1
  rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

end ComB

end

end AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
