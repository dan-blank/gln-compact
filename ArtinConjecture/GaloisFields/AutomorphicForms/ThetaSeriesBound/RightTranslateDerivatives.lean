import ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import ArtinConjecture.GaloisFields.Statements.CuspForms.ModerateGrowthBounded
import ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
import ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LocalConstancy
import ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaCentralInvariance
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.CuspidalModerateGrowthBound (HasTrivialInfiniteComponents)

variable {k : Fld} [NumberField k] [IsCMField k]

section sys
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
  {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem off0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp

theorem fin_eq (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (x y : RamanujanSelberg.G k (2 * n + 1))
    (hx : g.InAdelicSymmetricSpace x) (hy : g.InAdelicSymmetricSpace y) (h : ArtinGaloisProofs.ThetaRegularity.fp x = ArtinGaloisProofs.ThetaRegularity.fp y) : S.Φf i 0 x = S.Φf i 0 y := by
  obtain ⟨f, -, -, hPure⟩ := S.pure i 0 off0
  obtain ⟨Φs, Φi, hΦ, -⟩ := hPure
  refine (hΦ x hx).trans (Eq.trans ?_ (hΦ y hy).symm)
  simp only [ArtinGaloisProofs.ThetaRegularity.cpt_of_fp h]

theorem fin_cont (hcs : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (s : RamanujanSelberg.G k (2 * n + 1))
    (hs : g.InAdelicSymmetricSpace s) : Continuous fun y => S.Φf i 0 (g.act s y) := by
  obtain ⟨C0, hC0⟩ := S.size
  obtain ⟨Lv, -, hSz⟩ := hC0 i 0 off0
  exact ArtinGaloisProofs.ThetaRegularity.locCst k (2 * n + 1) Lv _ hSz.pos (hSz.lev _ hs) fun y y' h =>
    fin_eq hcs S i _ _ (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hs _) (ArtinGaloisProofs.ThetaRegularity.symmetricSpace_act_mem_of_standardConj hcs g hs _)
      (ArtinGaloisProofs.ThetaRegularity.fp_act hcs g _ (ArtinGaloisProofs.ThetaRegularity.fp_eq.mpr h))

end sys
end ArtinGaloisProofs.ThetaCentralInvariance
