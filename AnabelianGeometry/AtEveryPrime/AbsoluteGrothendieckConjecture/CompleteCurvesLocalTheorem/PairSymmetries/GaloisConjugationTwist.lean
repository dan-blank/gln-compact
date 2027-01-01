import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.GaloisConjugationTwist
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.NormaliserOpenGroup


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem conj_mem_weight_one_homs₂_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) (φ : M.V → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p X.ρ M.V 1) :
    (fun w : M.V => φ ⟨v * w * v⁻¹, (hN w).1 w.2⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
  simp only [HomsOfWeight₂, isCyclotomicEigenHom, isContinuousHomToCp, Set.mem_setOf_eq] at hφ ⊢
  obtain ⟨H, hHo, hHle, ⟨hc, hadd⟩, hE⟩ := hφ
  refine ⟨H ⊓ coboundaryMemSubgroupAtEveryPrime p X M act hP v, ?_, inf_le_left.trans hHle, ⟨?_, fun a b => ?_⟩, fun σ hσ u hu => ?_⟩
  · rw [Subgroup.coe_inf]
    exact hHo.inter (isOpen_coboundaryMemSubgroup_atEveryPrime p X M act hP v)
  · exact hc.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
  · rw [← hadd]
    refine congrArg φ (Subtype.ext ?_)
    show v * ((a : X.F) * b) * v⁻¹ = (v * a * v⁻¹) * (v * b * v⁻¹)
    group
  · obtain ⟨hσH, hσG, h0, hσV⟩ := Subgroup.mem_inf.1 hσ
    rw [Subtype.coe_eta] at hσV
    have hx : X.ρ σ (v * u * v⁻¹) ∈ M.V := (hP.2.1 σ hσG _).2 ((hN u).1 u.2)
    have hk : v * (v⁻¹ * X.ρ σ v) * v⁻¹ ∈ M.V := (hN _).1 hσV
    have e : v * X.ρ σ u * v⁻¹ = (v * (v⁻¹ * X.ρ σ v) * v⁻¹)⁻¹ * X.ρ σ (v * u * v⁻¹) *
        (v * (v⁻¹ * X.ρ σ v) * v⁻¹) := by
      rw [map_mul, map_mul, map_inv]; group
    have e' : (⟨v * X.ρ σ u * v⁻¹, (hN _).1 hu⟩ : M.V) =
        (⟨_, hk⟩ : M.V)⁻¹ * ⟨_, hx⟩ * ⟨_, hk⟩ := Subtype.ext e
    show φ ⟨v * X.ρ σ u * v⁻¹, (hN _).1 hu⟩ = _
    rw [e', additive_apply_inv_mul_mul p hadd]
    exact hE σ hσH ⟨v * u * v⁻¹, (hN u).1 u.2⟩ hx

theorem pair_ab_mul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) : M.ab (a * b) = M.ab a + M.ab b := by
  funext i
  have h1 := (hP.2.2.1 i).2 _ ha _ hb
  try simp only at h1
  rw [Pi.add_apply, h1]

theorem pair_ab_inv_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    {a : X.F} (ha : a ∈ M.V) : M.ab a⁻¹ = -M.ab a := by
  funext i
  have h1 := isHom_map_inv₅ p (hP.2.2.1 i) ha
  try simp only at h1
  rw [Pi.neg_apply, h1]

theorem ab_conj_eq_zero_of_normalises_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) {w : X.F} (hw : w ∈ M.V)
    (h0 : M.ab w = 0) : M.ab (v * w * v⁻¹) = 0 :=
  (hF ⟨_, (hN w).1 hw⟩).2 fun φ hφ => (hF ⟨w, hw⟩).1 h0 _ (conj_mem_weight_one_homs₂_atEveryPrime p X M act hP v hN φ hφ)

theorem ab_conj_congr_of_normalises_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ v * w * v⁻¹ ∈ M.V) {w w' : X.F} (hw : w ∈ M.V)
    (hw' : w' ∈ M.V) (he : M.ab w = M.ab w') : M.ab (v * w * v⁻¹) = M.ab (v * w' * v⁻¹) := by
  have hm : w'⁻¹ * w ∈ M.V := M.V.mul_mem (M.V.inv_mem hw') hw
  have h0 : M.ab (w'⁻¹ * w) = 0 := by
    rw [pair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw') hw, pair_ab_inv_atEveryPrime p M act hP hw', he, neg_add_cancel]
  have e : v * w * v⁻¹ = (v * w' * v⁻¹) * (v * (w'⁻¹ * w) * v⁻¹) := by group
  rw [e, pair_ab_mul_atEveryPrime p M act hP ((hN _).1 hw') ((hN _).1 hm), ab_conj_eq_zero_of_normalises_atEveryPrime p X M act hP hF v hN hm h0,
    add_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair



namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_transport_conj_of_mem_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (v : X.F) (hv : v ∈ M.V) (δ : z.G.De) :
    ∃ t : TrAtEveryPrime z z, t.y.Conj v ∧ t.N = 1 ∧ (∀ x, t.γ x = δ.1 x) ∧ ∀ x, t.map x = δ.1 x + z.β (M.ab v) := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hw : ∀ j, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧
      isCyclotomicEigenHom p X.ρ M.V H 1 (fun w : M.V => form (z.c j) (M.ab w)) := fun j => z.c_wt j
  choose Hj hHo hHle hE using hw
  refine ⟨⟨innerConjSymmetryAtEveryPrime p M v hv, 1, innerConjSymmetry_lat_one_atEveryPrime p M z v hv, δ.1,
    norm_De_apply p z.G δ, fun a => ?_, fun j => ?_,
    fun j => form (z.c j) (M.ab v), ⟨act.G ⊓ ⨅ j, Hj j, ?_, fun τ hτ j => ?_⟩⟩,
    ⟨rfl, fun w _ => rfl⟩, rfl, fun x => rfl, fun x => ?_⟩
  · show δ.1 (z.G.io a) = z.G.io ((1 : padicAbsGaloisGroup p) • a)
    rw [De_apply_io]
    exact congrArg z.G.io (one_smul (padicAbsGaloisGroup p) a).symm
  · rw [De_apply_theta]
    simp [Matrix.one_apply, apply_ite z.G.io]
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact act.G_open.inter (isOpen_iInter_of_finite hHo)
  · have hτG : τ ∈ act.G := (Subgroup.mem_inf.1 hτ).1
    have hτj : τ ∈ Hj j := Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hτ).2 j
    have h0 : τ ∈ X.H0 := hP.1 hτG
    have hρv : X.ρ ⟨τ, h0⟩ v ∈ M.V := (hP.2.1 ⟨τ, h0⟩ hτG v).2 hv
    have hu : (innerConjSymmetryAtEveryPrime p M v hv).u τ = v⁻¹ * X.ρ ⟨τ, h0⟩ v := by simp [innerConjSymmetryAtEveryPrime, h0]
    have hab : M.ab (v⁻¹ * X.ρ ⟨τ, h0⟩ v) = -M.ab v + M.ab (X.ρ ⟨τ, h0⟩ v) := by
      funext i
      have h1 := (hP.2.2.1 i).2 _ (M.V.inv_mem hv) _ hρv
      have h2 := isHom_map_inv₅ p (hP.2.2.1 i) hv
      simp only at h1 h2
      rw [Pi.add_apply, Pi.neg_apply, h1, h2]
    have hE' := (hE j).2 ⟨τ, h0⟩ hτj ⟨v, hv⟩ hρv
    simp only at hE'
    show form (z.c j) (M.ab ((innerConjSymmetryAtEveryPrime p M v hv).u τ)) = _
    rw [hu, hab, form_map_add, form_map_neg, hE']
    have hc : (rankOneBaseCp p).ι ((inertiaCyclotomicChar p τ ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) = chi p (τ : padicAbsGaloisGroup p) := by
      rw [zpow_one]; rfl
    rw [hc]
    show _ = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • form (z.c j) (M.ab v) - form (z.c j) (M.ab v)
    have hs : (τ : padicInertiaSubgroup p) • form (z.c j) (M.ab v) = (τ : padicAbsGaloisGroup p) • form (z.c j) (M.ab v) := rfl
    rw [hs]
    ring
  · show z.G.io (chi p 1) * δ.1 (x + ∑ j, z.G.θ j * z.G.io (form (z.c j) (M.ab v))) = _
    rw [chi_map_one₂, map_one, one_mul, map_add, map_sum]
    simp only [map_mul, De_apply_io, De_apply_theta]
    rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.TransportRankOne.Pair
