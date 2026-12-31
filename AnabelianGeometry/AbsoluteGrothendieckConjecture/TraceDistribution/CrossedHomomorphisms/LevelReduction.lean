import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem s3_pow_ne (k : ℕ) : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem s3_neZero (k : ℕ) : NeZero (p ^ k) := ⟨s3_pow_ne p k⟩

attribute [local instance] s3_neZero

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
