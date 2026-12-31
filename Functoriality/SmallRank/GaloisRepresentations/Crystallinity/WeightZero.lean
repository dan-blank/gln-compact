import Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.Main
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
import Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.AscentDescent
import Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SupercuspidalComponent
import Functoriality.SmallRank.GaloisRepresentations.Patching.QuadraticFields
import Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
namespace Crystallinity
open UnitaryTraceFormula
theorem crD_of (h : SpectralInputs) : CrD := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, -, gp, -, -, -, -, -, -, -, -, gl, -⟩ := id h
  exact cRD h (uP h (kEY h)) (conjugatePlaceReduction_holds h0 lr gl) (fS0 h0 hl lr gp cAR) crystalline_of_supercuspidal_place
theorem crC_of (h : SpectralInputs) : CrC :=
  cRC h (descentOfInputs_holds h (kEY h) (uP h (kEY h)) (seed h.1)) qF bCQ pLC conjugateSelfDualPolarisation_holds₃ (crD_of h)
end Crystallinity
