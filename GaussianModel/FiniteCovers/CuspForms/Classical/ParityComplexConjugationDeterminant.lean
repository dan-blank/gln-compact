import GaussianModel.FiniteCovers.Statement.ClassicalModularForms
import GaussianModel.FiniteCovers.Assembly.GaloisNumberFieldEmbedding
import GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Motives
import GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

namespace FiniteCoverTheory.Rational
open NumberField IsDedekindDomain Filter Topology Statement
variable {F : Type} [Field F] [NumberField F] {N : ℕ} [NeZero N]

theorem eventually_notMem (F : Type) [Field F] [NumberField F] (N : ℕ) [NeZero N] : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ↑N ∉ v.asIdeal := by
  simpa using Ideal.finite_factors (I := .span {(N : 𝓞 F)}) (by simp [NeZero.ne N])

end FiniteCoverTheory.Rational
