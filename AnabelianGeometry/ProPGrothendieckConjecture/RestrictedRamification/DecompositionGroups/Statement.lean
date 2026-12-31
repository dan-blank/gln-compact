import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def MM : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ AA fun p m _ K M _ _ _ _ _ _ _ => p = q → ∃ x : Ideal (𝓞 M), IsPlaceOver₃ m x ∧ ¬ IsPlaceWithInfiniteOrbit m K x
end ProPGrothendieck.RestrictedRamification.B
