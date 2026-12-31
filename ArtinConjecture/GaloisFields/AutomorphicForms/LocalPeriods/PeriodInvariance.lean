import ArtinConjecture.GaloisFields.AutomorphicForms.LocalPeriods.RightTranslates
import ArtinConjecture.GaloisFields.Statements.Periods.PeriodInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WhittakerRightTranslates₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.Lo ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
variable {k : Fld} [NumberField k] [IsCMField k]

theorem cpt_act_local (hB : BarLoc) (hC : ConjStd) (g : GlobalChoices k) {N : ℕ} (v : (places k).V) (w : RamanujanSelberg.Pl k) (hw : w = v.1)
    (y y' : RamanujanSelberg.G k N) (h1 : cpt v.1 y = cpt v.1 y') (h2 : cpt (conjOf v.1) y = cpt (conjOf v.1) y') :
    cpt w (g.act 1 y) = cpt w (g.act 1 y') := by
  subst hw
  simp only [GlobalChoices.act, mul_one, map_mul, map_inv, h1, hB hC k g N v.1 y y' h2]

theorem cpt_mem_KO_of_integralOffPlacesIndicator_eq_one {E : Finset (places k).V} {N : ℕ} {y : RamanujanSelberg.G k N} (h : IntegralOffPlacesIndicator E y = 1) :
    ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1) → cpt w y ∈ RamanujanSelberg.KO w N := by
  unfold IntegralOffPlacesIndicator at h
  split_ifs at h with hc
  · exact hc
  · norm_num at h

theorem integralOffPlacesIndicator_eq_zero_of_ne_one {E : Finset (places k).V} {N : ℕ} {y : RamanujanSelberg.G k N} (h : IntegralOffPlacesIndicator E y ≠ 1) : IntegralOffPlacesIndicator E y = 0 := by
  unfold IntegralOffPlacesIndicator at h ⊢
  split_ifs at h ⊢ with hc
  · exact absurd rfl h
  · rfl

theorem perInvB_of (hPH : PeriodLeftTranslationInvariant) (hL : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.Lift) : PerInvB := by
  intro hIn hTr hSC hCS hSp k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S hSY d hd c hc i τ π φ Wi Wf hM hIs hGd hFW
    hIM y hK
  obtain ⟨h, hhGF, hhI, hhK, hhloc⟩ := hL hCS k g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y hK
  have e1 := hc i τ π (rt φ y) (shI Wi y) (shF Wf y) hM (inSp_rightTranslate hSp hIs y) (translateOfKFinite_rightTranslate hIs hGd.1 y) (whittakerFactorisation_rightTranslate hFW y)
    (mem_localModel_rightTranslate hIM (cpt_mem_KO_of_integralOffPlacesIndicator_eq_one hK))
  have e2 := hc i τ π (rt φ (h * y)) (shI Wi (h * y)) (shF Wf (h * y)) hM (inSp_rightTranslate hSp hIs (h * y))
    (translateOfKFinite_rightTranslate hIs hGd.1 (h * y)) (whittakerFactorisation_rightTranslate hFW (h * y)) (mem_localModel_rightTranslate hIM (cpt_mem_KO_of_integralOffPlacesIndicator_eq_one hhK))
  have e3 := hPH hIn hTr hSC hCS k k' L K hS T gc hB g n O hn κ Tw hTw S hSY d hd i τ φ hIs hGd h hhGF y
  have hsh : shI Wi (h * y) = shI Wi y := by
    funext m
    simp only [shI, archimedeanComponent_mul, hhI, one_mul]
  rw [← e1, ← e3, e2, hsh, Finset.prod_congr rfl fun v hv => hhloc Wf v hv]

end ArtinGaloisProofs.WhittakerRightTranslates₂
