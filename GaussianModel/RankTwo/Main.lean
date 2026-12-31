import GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.Main
import GaussianModel.RankTwo.Automorphic.EigenformExistence.Main
import GaussianModel.RankTwo.Automorphic.GeometricDatum
import GaussianModel.RankTwo.Automorphic.Main

namespace RankTwoForms.Main

theorem riemann_hypothesis_gl2_cusp_forms : Statement.Claims := Automorphic.claims (forall_settles settles)
theorem galois : Automorphic.GaloisClaim := Automorphic.galois (forall_settles settles)

end RankTwoForms.Main
