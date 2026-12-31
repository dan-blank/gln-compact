import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.WhittakerCoefficient
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.SameComponents
import ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Arch
open ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding RankinSelbergTheory.WhittakerModels.XArch
open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k] [IsCMField k] {N n : ℕ} {Tw : Tower2 k} {i i' : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}

theorem kFin_iff (φ : RankinSelbergTheory.G k N → ℂ) : IsArchimedeanKFinite (fun x => φ (e x)) ↔ AutomorphicRepresentationsGL.IsRightTranslationFinite ((·, 1) '' (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL k N : Set (RankinSelbergTheory.ArchimedeanGL₃ k N))) φ := by
  have key (w : AutomorphicRepresentationsGL.CP k) : FiniteDimensional ℂ (Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      u.val ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ (e (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w.1 u))}) ↔ AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.jC w '' AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) φ := by
    refine Module.Finite.iff_fg.trans (.trans ?_ Module.Finite.iff_fg.symm)
    rw [← Submodule.fg_map_iff _ (LinearMap.funLeft_injective_of_surjective ℂ ℂ _ (e (K := k) (n := N)).surjective), Submodule.map_span, Set.image_image, Set.image_image]
    refine iff_of_eq (congrArg _ (congrArg _ (Set.ext fun f => exists_congr fun u => and_congr (Matrix.mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm) ?_)))
    simp only [map_mul, ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, (RamanujanSelberg.isoB k N e isAdelicModelComparison_productModelEquiv).2.2.2.1 w]; exact eq_comm
  refine ⟨fun h => rightFinite_mono (rightFinite_pi (H := RankinSelbergTheory.G k N) ((MonoidHom.inl _ _).comp (.inr _ _)) (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) fun w => ?_) ?_,
    fun h w => (key ⟨w, IsTotallyComplex.isComplex w⟩).2 (rightFinite_mono h ?_)⟩
  · exact (key w).1 (h w.1)
  · rintro _ ⟨u, m, rfl⟩
    exact ⟨u.2, fun w => m.2 w trivial, Prod.ext (Prod.ext (funext fun w =>
      absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))) rfl) rfl⟩
  · rintro _ ⟨u, m, rfl⟩; exact ⟨_, (RankinSelbergTheory.WhittakerModels.plC _).k1 u m, rfl⟩

end ArtinSoluble.X.A12.Arch
