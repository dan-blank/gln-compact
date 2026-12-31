import ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
namespace ArtinSoluble.X.Fr
theorem San_holds : LocalCorrespondence.LocalDataNonempty := by
  have h := LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  unfold LocalCorrespondence.LLC at h
  tauto
theorem InfLink_holds : AutomorphicRepresentation.InfLink := (AutomorphicRepComparison.checks2G ModusPonensForm.ga1).2.2.2.1
end ArtinSoluble.X.Fr
