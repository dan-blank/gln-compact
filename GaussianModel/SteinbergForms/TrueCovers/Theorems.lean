import GaussianModel.SteinbergForms.TrueCovers.Main
import GaussianModel.SteinbergForms.TrueCovers.Spin.Main
import GaussianModel.SteinbergForms.Definite.WangSpecialCase.Main
import GaussianModel.SteinbergForms.Main

namespace SteinbergForms.Final

instance : Actual.RankAtLeast := Actual.rankAtLeast geometry

instance : Actual.RankAtMost := ⟨fun h a => Definite.rank_le h a _⟩

instance : Actual.HasCovers := Actual.hasCovers geometry

theorem trueCovers : Statement.TrueCovers := Actual.trueCovers

end SteinbergForms.Final
