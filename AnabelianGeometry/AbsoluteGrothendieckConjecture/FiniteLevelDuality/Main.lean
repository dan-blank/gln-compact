import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UniversalCrossedHomomorphisms
import AnabelianGeometry.PadicSection.Covers.Heisenberg
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Exactness.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Descent.Descent
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.Main

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
variable (p : ℕ) [Fact p.Prime]

theorem koszulDivisibility_holds : KoszulDivisibility p :=
  koszulDivisibility_of_descent p (koszul_descent_of_exact_of_kernel_of_degree p (koszul_exact_in_positive_degree (p := p)) (koszul_kernel_degree_zero (p := p)) (koszulDifferential_raises_degree (p := p)))

end AbsoluteGrothendieck.DualityKoszulLatticeNorm
