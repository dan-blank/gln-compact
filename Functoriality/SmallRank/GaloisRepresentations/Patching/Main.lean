import Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Functoriality.SmallRank.GaloisRepresentations.Patching.UniversalDeformation
import Functoriality.SmallRank.GaloisRepresentations.Patching.FirstOrderDeformations
import Functoriality.SmallRank.GaloisRepresentations.Patching.FromGaloisCohomology
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Functoriality.SmallRank.GaloisRepresentations.Patching.IharaAvoidance
import Functoriality.SmallRank.GaloisRepresentations.Patching.IharaAvoidance02
import Functoriality.SmallRank.GaloisRepresentations.Patching.AutomorphyCongruence
import Functoriality.SmallRank.GaloisRepresentations.Patching.ChangeOfLevel
import Functoriality.SmallRank.GaloisRepresentations.Patching.UnipotentMatrices
import Functoriality.SmallRank.GaloisRepresentations.Patching.RootsOfUnityModEll
import Functoriality.SmallRank.GaloisRepresentations.Patching.PairOfSystems
import Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField

namespace RankTwoModularityLifting
theorem LI.patchMain : LI.GaloisPatchingTheorem₂ :=
  LI.patch _root_.PolarisedDeformation.GreenbergWilesCohomology.greenberg_wiles_inequality LI.D.univ LI.D.pts LI.D.tWb LI.D.frm LI.D.adEx LI.D.taylorWilesData_exist
    (LI.D.gen _root_.PolarisedDeformation.D.schur LI.D.tWb LI.D.adEx)
theorem LR.A.taylorWiles_systems_exist : LR.T.TaylorWilesSystemsExist₃ :=
  fun l a _ E F L _ T ρb Γ _ U Δ D ι _ _ κ _ τ 𝒜 S h =>
    _root_.TameTaylorWilesSystems.A.sysT l a E F L T ρb Γ U Δ D ι κ τ 𝒜 S h.weak
end RankTwoModularityLifting

namespace RankTwoModularityLifting
theorem liftMain : IwahoriLevelLifting₂ :=
  lift_of (core LI.patchMain iA2) automorphicForms_complex_to_adic (pair_of_taylorWiles_systems LR.A.taylorWiles_systems_exist up ty0 (g4 up root nil) nil) root nil
end RankTwoModularityLifting
