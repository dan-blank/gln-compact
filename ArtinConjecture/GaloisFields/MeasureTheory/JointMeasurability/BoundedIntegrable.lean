import ArtinConjecture.GaloisFields.Statements.Periods.FlickerGlobalIdentity
import ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.QuotientForm
import ArtinConjecture.GaloisFields.Statements.Periods.LocalInvarianceHypotheses
import ArtinConjecture.GaloisFields.Adeles.Conjugation.FixedPointIsomorphism
import ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.AutomorphicVectorIntegrability
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

theorem exists_admissible_measureDatum (hCS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) :
    ∃ d : UnfoldingMeasureData g N, d.IsAdmissibleMeasureData := by
  have hFix := ArtinGalois.AutomorphicHeckeAnalysis.Wl.xFix_holds hCS
  obtain ⟨μF, DF, e1, e2, e3, e4, e5⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_biinvariant_measure_fundamentalDomain hFix g N
  obtain ⟨R, hRGQ, hdec, e, he⟩ := ArtinGaloisProofs.MeanTestUnfolding.exists_orbit_representative k g N
  have hGQc : (RationalGeneralLinear k N : Set (RamanujanSelberg.G k N)).Countable :=
    Set.countable_coe_iff.mp (ArtinGaloisProofs.MeanTestUnfolding.countable_GQ (k := k) (N := N))
  have hRc : Countable R := (Set.Countable.mono hRGQ hGQc).to_subtype
  have := (g.Z N).h
  exact ⟨⟨μF, DF, ⋃ ρ : R, ρ.1 • (g.Z N).D⟩, e1, e2, e3, e4, e5, ArtinGaloisProofs.MeanTestUnfolding.fd_union (g.Z N).μ (RationalGeneralLinear k N) _
      (sup_le inf_le_left (ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints (k := k))) R hRGQ hdec _ (g.Z N).fd⟩

end ArtinGaloisProofs.AutomorphicVectorIntegrability
