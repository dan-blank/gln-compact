import ArtinConjecture.GaloisFields.TraceFormula.InertSpectralKernel.AverageFormula
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertKernelAdjoint
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.InertLocalGlobalComparison

variable {k : Fld} [NumberField k] [IsCMField k]

theorem inertMirabolicAverage_locallyConstant_compactSupport (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {r' : ℕ}
    (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (P0 : Subgroup ((g.Qi v h).x.G (r' + 1)))
    (ψ0 : (g.Qi v h).x.G (r' + 1) → ℂ) (μ0 : Measure ((g.Qi v h).x.G (r' + 1)))
    (hPc : IsCompactMirabolicDatum (g.Qi v h).Dx.ψ V₀ P0 ψ0) (hH : IsHaarProbabilityOnSubgroup P0 μ0)
    (hT : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ) (hlc : IsLocallyConstant hT) (hcs : HasCompactSupport hT) :
    IsLocallyConstant (inertMirabolicAverage₂ g v h μ0 ψ0 hT) ∧ HasCompactSupport (inertMirabolicAverage₂ g v h μ0 ψ0 hT) := by
  obtain ⟨hprob, hnull, -, -⟩ := id hH
  have hcpt : IsCompact (P0 : Set ((g.Qi v h).x.G (r' + 1))) := hPc.1
  rw [inertMirabolicAverage_eq]
  set hE : (g.Qi v h).x.G (r' + 1) → ℂ := fun a => hT (E g v h (r' + 1) a) with hhE
  have hElc : IsLocallyConstant hE := hlc.comp_continuous (E g v h (r' + 1)).continuous
  have hEcs : HasCompactSupport hE := hcs.comp_homeomorph (E g v h (r' + 1)).toHomeomorph
  obtain ⟨V, hVo, hV⟩ := lc_level hE hElc hEcs
  obtain ⟨U, hUo, -, hUV, hN⟩ := good_sub P0 hcpt (V : Set _) (hVo.mem_nhds V.one_mem)
  have hinvA : ∀ y, ∀ u ∈ U, characterAverageAdjoint μ0 ψ0 hE (y * u) = characterAverageAdjoint μ0 ψ0 hE y := fun y u hu =>
    int_right_inv hnull hN hE (fun y u hu => hV y u (hUV hu)) (fun p => (ψ0 p)⁻¹) y u hu
  refine ⟨?_, ?_⟩
  · exact (lc_of_inv _ U hUo fun a p hp => hinvA a p hp).comp_continuous (E g v h (r' + 1)).symm.continuous
  · exact (adj_supp hcpt hnull (fun p => (ψ0 p)⁻¹) hE hEcs).comp_homeomorph (E g v h (r' + 1)).symm.toHomeomorph

theorem ind_mul {X : Type} (s : Set X) (f : X → ℂ) : (fun x => s.indicator (1 : X → ℂ) x * f x) = s.indicator f := by
  funext x; by_cases hx : x ∈ s <;> simp [hx]

end ArtinGaloisProofs.InertKernelAdjoint
