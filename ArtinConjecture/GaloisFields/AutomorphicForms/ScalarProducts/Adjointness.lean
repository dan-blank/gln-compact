import ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.RankOneForms
import ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGaloisProofs.AutomorphicInductionCharacters
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem res_res [Field M] [NumberField M] [Algebra F M] [Algebra K M] [IsScalarTower F K M] (a : Dat F) :
    res M (res K a) = res M a := by
  funext w m
  have h : w.asIdeal.inertiaDeg (𝓞 F) = (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) := by
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact Ideal.inertiaDeg_tower ..
  show a ((w.under (𝓞 K)).under (𝓞 F)) _ = a (w.under (𝓞 F)) _
  rw [h, mul_assoc]
  congr 1
  exact HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)

end ArtinGaloisProofs.e_s1
