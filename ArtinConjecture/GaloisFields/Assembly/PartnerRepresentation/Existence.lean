import ArtinConjecture.GaloisFields.Statements.FamilyModel.PartnerExistence
import ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import ArtinConjecture.GaloisFields.Statements.GlobalData.BrauerHassePrinciple
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.CyclotomicFixed
import Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower

set_option autoImplicit false

theorem ArtinGalois.J5.partnerB2_exists_holds : ArtinGalois.J5.PartnerB2_exists := by
  unfold ArtinGalois.J5.PartnerB2_exists
  intro B Δ
  have hc := ArtinGalois.AutomorphyLiftingGlobalData.conjugationExistsOfOnto_holds ArtinGalois.BNodes6.i9Onto_holds
  have ha := ArtinGalois.AutomorphyLiftingGlobalData.c_axis_holds
  unfold ArtinGalois.BNodes.ForAllGlobalDataNine at hc
  unfold ArtinGalois.AutomorphyLiftingGlobalData.C_axis ArtinGalois.BNodes.ForAllGlobalDataNine at ha
  exact ⟨hc _ _ _ _ _ _ _ _ _ Δ.d9, ha _ _ _ _ _ _ _ _ _ Δ.d9⟩
