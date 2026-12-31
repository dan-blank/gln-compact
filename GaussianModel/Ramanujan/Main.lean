import GaussianModel.Ramanujan.GramIntersectionMatrix.Main
import GaussianModel.Ramanujan.Automorphic.EveryRank
import GaussianModel.Ramanujan.BaseChange.Main
import GaussianModel.RankTwo.Main

namespace RamanujanBound.Main
open RamanujanBound.Statement

theorem ramanujan (n : ℕ) : Ramanujan n := Change.ramanujan (Cusp.beyond RankTwoForms.Main.riemann_hypothesis_gl2_cusp_forms) n

end RamanujanBound.Main
