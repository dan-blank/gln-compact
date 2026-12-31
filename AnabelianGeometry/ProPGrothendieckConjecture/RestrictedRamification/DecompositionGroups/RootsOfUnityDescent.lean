import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowers

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] (F : Type) {N : Type} [Field F] [Field N] [Algebra F N] (e : Multiplicative (ZMod p) →* 𝓞 N)
def lpE : Prop := Function.Injective e ∧ (∀ z : N, z ^ p = 1 → ∃ t, (e t : N) = z) ∧ ∀ (g : N ≃ₐ[F] N) t, g • e t = e t
variable {F e}
variable [NumberField F] [IsAlgClosure F N] (he : lpE F e)
include he
end
end ProPGrothendieck.RestrictedRamification.B
