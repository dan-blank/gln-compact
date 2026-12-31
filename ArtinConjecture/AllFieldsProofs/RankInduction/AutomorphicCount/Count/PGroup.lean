import ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.EigenformStatements
import ArtinConjecture.AllFieldsProofs.AdelicLevels.CyclicPermutationPGroup.Frame
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem pGroup_holds : PGroupP := by
  intro k _ _ n unr so p _ _ hdvd hw ha
  obtain ⟨Δ, g₀, h1, h2, h3, h4, h5, h6, h7⟩ := ArtinAllFieldsProofs.CyclicPermutationEigenvector.exists_pgroup k n unr so p hdvd hw ha
  exact ⟨Δ, g₀, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
