import ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.WhittakerKernel
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K)

theorem update_snd_mul_eq_mul_embS_map (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) (κ : (LocalCorrespondence.lf (i2 g v h).1).G r) :
    Function.update y (i2 g v h) (y (i2 g v h) * κ) = y * splitPlacePoint g v h e 1 (Matrix.GeneralLinearGroup.map e.toRingHom κ) := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_of_ne (i12 g v h), Pi.mul_apply]
    exact ((mul_one _).symm.trans (congrArg _ (splitEmbed_apply_fst g v h e 1 _).symm))
  · rw [Function.update_self, Pi.mul_apply]
    exact congrArg _ ((splitEmbed_apply_snd g v h e 1 _).trans (map_map_e' g v h e κ)).symm
end glob

end ArtinGaloisProofs.SplitPairEmbedding
