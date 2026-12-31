import GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence
import GaussianModel.FiniteCovers.CuspForms.Classical.ParityComplexConjugationDeterminant

namespace FiniteCoverTheory.Rational
open Statement NumberField IsDedekindDomain Filter CongruenceSubgroup
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

variable (N) in
theorem eventually_not_dvd : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, ¬v.asIdeal.absNorm ∣ N :=
  (eventually_notMem ℚ N).mono fun _ => mt nat_mem_iff.2

end FiniteCoverTheory.Rational
