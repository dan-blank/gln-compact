import GaussianModel.Foundations.Motives.ClassicalTheorems.PrimeWeights
import GaussianModel.Foundations.Motives.ClassicalTheorems.IntervalWeights
import GaussianModel.Foundations.Motives.ClassicalTheorems.Kronecker
import GaussianModel.Foundations.Motives.ClassicalTheorems.TrivialAction
import GaussianModel.Foundations.Motives.Arithmetic.Angles
import GaussianModel.Foundations.RiemannHypothesisAndCodes

namespace GaussianFoundations.Motives
open Filter Integers

instance primeWeights : PrimeWeights := Classic.primeWeights (Main.hecke ℚ 1)

end GaussianFoundations.Motives
