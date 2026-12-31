import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs

open Filter Complex AutomorphicGLn.Statement NumberField FormsAsCovers.Summit.Tempered

noncomputable section
namespace GeneralLinearForms.Link.R
namespace IndP

variable {k : Type} [Field k] [NumberField k]

theorem placeNorm_rat_eq_prime (p : Place ℚ) : ResidueFieldSize p = (Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) := GaussianFoundations.Theta.pnorm_rat p

theorem prime_placeNorm_rat (p : Place ℚ) : (ResidueFieldSize p).Prime := placeNorm_rat_eq_prime p ▸ (Rat.HeightOneSpectrum.primesEquiv p).2

end IndP

end GeneralLinearForms.Link.R
