import ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.RieszRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.L9

theorem wtP_eq {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
    {i : ArtinGalois.PW.Fam Tw} (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i) :
    wtP (T := T) (gc := gc) g Φs τ = ∏ v ∈ (W0 T Tw n gc).S, weightAtPlace T Tw n gc g Φs Φi τ v := by
  unfold wtP
  rw [← Finset.prod_coe_sort (W0 T Tw n gc).S (weightAtPlace T Tw n gc g Φs Φi τ)]
  apply Finset.prod_congr rfl
  intro v _
  unfold weightAtPlace
  by_cases h : (places k).split v.1
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    exact (if_pos v.2).symm

end ArtinGaloisProofs.MeanTestSpectralIdentity
