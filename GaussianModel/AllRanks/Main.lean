import GaussianModel.AllRanks.HodgeSign.Main
import GaussianModel.AllRanks.GeneratingSeries.Main
import GaussianModel.AllRanks.ModeratePlaces.Main

namespace FormsOfAllRanks.Main

theorem riemannHypothesis : Statement.RiemannHypothesis := Grand.riemannHypothesis_of_shtukas fun _ _ => Grand.nonempty_shtukas

theorem rankOne : Statement.RankOne := Grand.Cusp.rankOne

end FormsOfAllRanks.Main
