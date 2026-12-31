import ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeight
import ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.LocalComponent
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.MirabolicSupport
import ArtinConjecture.GaloisFields.Adeles.HaarFactorization.TestFunctionFactorization
import ArtinConjecture.GaloisFields.TraceFormula.TestFunctionBounds.LocalBoundedness
import ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.SplitPlaces
import ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.LocalComponentMap
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitRieszShellFunction
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

section sys
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem chosen_torus_element_addChar_ne_one (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw) :
    g.bar (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) = ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S ∧ (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S).val.IsDiag ∧
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) ∧
    ∀ v : (places k).V, v ∉ (W0 T Tw n gc).S → ∀ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ∀ a b : Fin (2 * n + 1),
      b.val = a.val + 1 →
      (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 →
        (g.Z (2 * n + 1)).ψl w ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val a a * ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val b b)⁻¹ * y) = 1) ∧
      ∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧
        (g.Z (2 * n + 1)).ψl w ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val a a * ((cpt w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)).val b b)⁻¹ * y) ≠ 1 := by
  obtain ⟨-, x, hx⟩ := hW
  have hE : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := ⟨x, hx⟩
  have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = hE.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0; rw [dif_pos hE]
  have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hE.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hE]
  have hsp := hE.choose_spec
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk, ← h1, ← h2] at hsp
  obtain ⟨-, hbar, -, hdiag, -, -, hex⟩ := hsp
  have hoff : ArtinGalois.SliceCentralCharacter.IsSupportedOffS T Tw n gc 0 := by intro p hp; simp at hp
  obtain ⟨D, hD, hpsi⟩ := hex i 0 hoff
  have hD' : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D := ⟨D, hD⟩
  refine ⟨hbar, hdiag, ?_, hpsi⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW; rw [dif_pos hD']; exact hD'.choose_spec

end sys
end ArtinGaloisProofs.SplitRieszShellFunction
