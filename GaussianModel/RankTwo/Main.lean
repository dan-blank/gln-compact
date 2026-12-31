import GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.HeckeOperator
import GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.OddEigenform
import GaussianModel.MaassForms.Automorphic.LSeries.Main
import GaussianModel.RankTwo.Automorphic.EigenformExistence.CompactOperator
import GaussianModel.RankTwo.Automorphic.EigenformExistence.HeckeCosets
import GaussianModel.RankTwo.Automorphic.EigenformExistence.Averaging
import GaussianModel.RankTwo.Automorphic.EigenformExistence.CongruenceCharacter
import GaussianModel.RankTwo.Automorphic.GeometricDatum
import GaussianModel.RankTwo.Automorphic.Main

namespace RankTwoForms.Main

theorem riemann_hypothesis_gl2_cusp_forms : Statement.Claims := Automorphic.claims (forall_settles settles)
theorem galois : Automorphic.GaloisClaim := Automorphic.galois (forall_settles settles)

end RankTwoForms.Main
