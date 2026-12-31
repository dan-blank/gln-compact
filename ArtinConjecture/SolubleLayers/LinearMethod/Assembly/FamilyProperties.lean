import ArtinConjecture.SolubleLayers.Core.Chain
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LocalCorrespondenceExists
import ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.TowerOfLevels
import ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import ArtinConjecture.SolubleLayers.AutomorphicForms.IdeleCharacters.CentralCharacterParameter
import ArtinConjecture.GaloisFields.Assembly.HidaFamilies.HypothesisFreePart
import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.OpenHypotheses
import ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.HypothesesHold
import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import ArtinConjecture.GaloisFields.Assembly.HidaFamilies.AutomorphicHypotheses02
import ArtinConjecture.GaloisFields.Families.CentralCharacter.Frobenius
import ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem ArtinSoluble.L.Nodes.MoreF.Fam_FFin_automorphicInputsUnconditional : every% ArtinGalois.Fam.FFin.AutomorphicInputsUnconditional := ArtinGalois.Fam.FFin.automorphicInputsUnconditional_holds
namespace ArtinSoluble
theorem L.Nodes.descentsToralLevelZero₂ : ArtinGalois.Fam.DescentsToralLevelZero := by
  have isL : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r := RegularReciprocity.LocalGlobal₂.locSan.1.2.2.1
  chain% [
    ArtinSoluble.L.Nodes.MoreF.Fam_FFin_automorphicInputsUnconditional, ArtinSoluble.X.Fr.TowLev.smo, ArtinSoluble.X.d8.X2_holds, ArtinSoluble.X.d9.CenParC_holds,
    ArtinGalois.CuspidalCohomologyInputs.cuspidalCohomologyInputsAll_holds, ArtinGalois.Fam.FAsmB.basicConclusionOfAutomorphicInputs_holds, ArtinSoluble.X.Fr.exists_isL]
theorem L.Nodes.MoreF.all : ArtinGalois.Fam.AutomorphicInputs ∧ ArtinGalois.Fam.CoefficientRingProperties ∧ ArtinGalois.Fam.WeightRingProperties ∧ ArtinGalois.Fam.TwistedFormsAreAnchors := by
  have isL : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r := RegularReciprocity.LocalGlobal₂.locSan.1.2.2.1
  chain% [
    ArtinSoluble.L.Nodes.MoreF.Fam_FFin_automorphicInputsUnconditional, ArtinSoluble.X.Fr.TowLev.smo, ArtinSoluble.X.d8.X2_holds, ArtinSoluble.X.d9.CenParC_holds,
    ArtinGalois.CuspidalCohomologyInputs.cuspidalCohomologyInputsAll_holds, ArtinGalois.Fam.FAsmB.basicConclusionOfAutomorphicInputs_holds, ArtinGalois.Fam.coefficientRingProperties_holds, ArtinGalois.Fam.weightRingImplication_holds,
    ArtinSoluble.X.Fr.exists_isL]
theorem L.Nodes.moreF_of_partF (hF : Main.FamilyTheorems) : Main.LayerFamilies.AuxiliaryFamilyStatements :=
  let ⟨i, o, s, a⟩ := MoreF.all
  have f := @ArtinGalois.Fam.n_ApiFake_holds Main.trueLoci hF.up i o s
  ⟨i, o, s, f, a, @ArtinGalois.Fam.F8_cen.n_Frob_holds Main.trueLoci hF.up i o s f⟩
end ArtinSoluble
