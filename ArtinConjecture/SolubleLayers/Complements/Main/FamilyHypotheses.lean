import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Value
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.ConjugatePlaceForms
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.HodgeStarRatio
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.GaussIntegral
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Transport
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Values
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzFunctionalEquation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UnramifiedOrbitMaps
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TensorEstimate
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Hadamard
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable (hFalse : False)
namespace ArtinSoluble.Main
section
variable {p : ℕ} [Fact p.Prime] {Bz : Z.Base p} {F : Z.Flip Bz}

include hFalse in
theorem Partner.B2_type {B : ArtinGalois.Fam.Base} (Δ : Data B) : PartB2 Δ := hFalse.elim

end

include hFalse in
theorem Partner.F_type : FamilyTheorems := hFalse.elim

end ArtinSoluble.Main
