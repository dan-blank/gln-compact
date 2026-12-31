import GaussianModel.FiniteCovers.MainTheoremPart01
import GaussianModel.FiniteCovers.Algebraicity.Main
import GaussianModel.FiniteCovers.CuspForms.AllPrimes.Main
import GaussianModel.FiniteCovers.CuspForms.Classical.Main

namespace FiniteCoverTheory.Main
open Statement

theorem components : Covers.Components := Join.components

theorem artin : Covers.Artin := Join.artin

theorem artin_representations : ArtinRepresentations := Join.artinRepresentations no_legs artin

theorem artin_at_every_prime : ArtinAtEveryPrime := Forms.AllPrimesCuspForms.artinAtEveryPrime artin_representations

end FiniteCoverTheory.Main
