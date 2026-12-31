import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UnitriangularCharacters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Exactness.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Descent.Descent
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Theta.Theta
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.LatticeNorm.NormModP

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
variable (p : ℕ) [Fact p.Prime]

theorem finiteLevelPoincareDuality_holds₂ : FiniteLevelPoincareDuality p := finiteLevelPoincareDuality_holds p

theorem freeSystemCharactersExist_holds : FreeSystemCharactersExist p := freeSystemCharactersExist_holds₂ p

theorem koszulDivisibility_holds : KoszulDivisibility p :=
  koszulDivisibility_of_descent p (koszul_descent_of_exact_of_kernel_of_degree p (koszul_exact_in_positive_degree (p := p)) (koszul_kernel_degree_zero (p := p)) (koszulDifferential_raises_degree (p := p)))

theorem automorphism_norm_maps_lattice_to_prime_smul : NormMapsLatticeIntoPrimeMultiple p := lattice_norm_mem_prime_smul (p := p)

end AbsoluteGrothendieck.DualityKoszulLatticeNorm
