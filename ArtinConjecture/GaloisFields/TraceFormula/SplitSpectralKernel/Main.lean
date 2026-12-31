import ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.AverageAlmostEverywhere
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

theorem update_splitEmbed_fst (c₁ c₂ : (g.Qs v h).x.G r) (a : (LocalCorrespondence.lf (i1 g v h).1).G r) :
    Function.update (splitPlacePoint g v h e c₁ c₂) (i1 g v h) a = splitPlacePoint g v h e a c₂ := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_self]; exact (splitEmbed_apply_fst g v h e a c₂).symm
  · rw [Function.update_of_ne (i12 g v h).symm]
    exact (splitEmbed_apply_snd g v h e c₁ c₂).trans (splitEmbed_apply_snd g v h e a c₂).symm

theorem update_splitEmbed_snd (c₁ c₂ : (g.Qs v h).x.G r) (b : (LocalCorrespondence.lf (i2 g v h).1).G r) :
    Function.update (splitPlacePoint g v h e c₁ c₂) (i2 g v h) b = splitPlacePoint g v h e c₁ (Matrix.GeneralLinearGroup.map e.toRingHom b) := by
  funext t
  rcases cases_T g v h t with rfl | rfl
  · rw [Function.update_of_ne (i12 g v h)]
    exact (splitEmbed_apply_fst g v h e c₁ c₂).trans (splitEmbed_apply_fst g v h e c₁ _).symm
  · rw [Function.update_self]
    exact ((splitEmbed_apply_snd g v h e c₁ _).trans (map_map_e' g v h e b)).symm
end glob
end ArtinGaloisProofs.SplitPairEmbedding

open NumberField MeasureTheory Topology Filter ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
