import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification
open scoped Pointwise
def ForAllKummerExtensionData (T : ∀ (p : ℕ) [Fact p.Prime] (K M : Type) [Field K] [Field M] [Algebra K M], Prop) : Prop :=
  AA fun p m _ K M _ _ _ _ _ _ _ => KummerCharacters₂.LogarithmMatrixZeroBlockBound p → (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → T p K M
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
