import GaussianModel.Foundations.Assembly.RiemannHypothesis
import GaussianModel.Foundations.Assembly.CriticalLine
import GaussianModel.Foundations.Assembly.GatesAndCharges
import GaussianModel.Foundations.Categories.LimitCategory.Main
import GaussianModel.Foundations.Categories.FirstLimit.VaryingDiagonalArgument
import GaussianModel.Foundations.Categories.RescaledCodes.HiddenLimitDivisors
import GaussianModel.Foundations.Categories.RescaledCodes.Kernels
import GaussianModel.Foundations.Categories.Completion.MetricCompletion
import GaussianModel.Foundations.Categories.Completion.MapsOfConstants
import GaussianModel.Foundations.Categories.Frames.Existence
import GaussianModel.Foundations.Categories.Frames.Kernels
import GaussianModel.Foundations.Categories.StrictConstants.Main

namespace GaussianFoundations.Main

theorem riemann : _root_.RiemannHypothesis := (Join.weilBound ℚ).zeta

theorem hecke : Statement.RiemannHypothesis := WeilBound.riemannHypothesis Join.weilBound

theorem hecke_ideles : Statement.IdelicRiemannHypothesis ∧ Statement.SameCharacters := ⟨WeilBound.idelic Join.weilBound, sameCharacters⟩

end GaussianFoundations.Main
