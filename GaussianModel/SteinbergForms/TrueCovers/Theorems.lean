import GaussianModel.SteinbergForms.TrueCovers.Statement.Covers
import GaussianModel.SteinbergForms.TrueCovers.Patching.Main
import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Main
import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.RealGammaFactor
import GaussianModel.SteinbergForms.TrueCovers.Infinity.Main
import GaussianModel.LanglandsGroup.Main
import GaussianModel.SteinbergForms.TrueCovers.Spin.Main
import GaussianModel.SteinbergForms.Definite.WangSpecialCase.Main
import GaussianModel.SteinbergForms.Main

namespace SteinbergForms.Final

instance : Actual.RankAtLeast := Actual.rankAtLeast geometry

instance : Actual.RankAtMost := ⟨fun h a => Definite.rank_le h a _⟩

instance : Actual.HasCovers := Actual.hasCovers geometry

end SteinbergForms.Final
