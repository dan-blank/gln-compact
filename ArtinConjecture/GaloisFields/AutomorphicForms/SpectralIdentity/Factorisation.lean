import ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

def ChosenPlacesDisjointSplit : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O =>
  (∀ v v' : (places k).V, v ≠ v' → v.1 ≠ v'.1 ∧ v.1 ≠ conjOf v'.1 ∧ conjOf v.1 ≠ v'.1 ∧ conjOf v.1 ≠ conjOf v'.1) ∧
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ v ∈ (W0 T Tw n gc).S, (places k).split v

def ConjCompletionIsoExists : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (v : (places k).V) (h : (places k).split v),
  (cjE (g.Qs v h).w (conjOf (g.Qs v h).w)).isSome

theorem reducedSubspace_one {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : RamanujanSelberg.Pl k)
    (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (h : (cjE w (conjOf w)).isSome) :
    ConjugateWhittakerFunction w Wf 1 = Wf (conjOf w) 1 := by
  unfold ConjugateWhittakerFunction
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  rw [he]
  simp only [map_one]

end ArtinGaloisProofs.MeanTestSpectralIdentity
