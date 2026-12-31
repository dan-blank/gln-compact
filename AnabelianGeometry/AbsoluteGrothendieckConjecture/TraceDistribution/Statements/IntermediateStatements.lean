import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def TracePowCoprimeEqTrace : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (X : Module.End ℚ_[p] M) (n b : ℕ), X ^ p ^ n = 1 → b.Coprime p →
    LinearMap.trace ℚ_[p] M (X ^ b) = LinearMap.trace ℚ_[p] M X

end
end AbsoluteGrothendieck.SecondMomentModules
