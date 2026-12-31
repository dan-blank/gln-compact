import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
open B

structure KummerRelation {F F' : Type} [Field F] [Field F'] (n : ℕ) (R : F → F' → Prop) : Prop where
  ne : ∀ f f', R f f' → f ≠ 0 ∧ f' ≠ 0
  tot : ∀ f : F, f ≠ 0 → ∃ f', R f f'
  tot' : ∀ f' : F', f' ≠ 0 → ∃ f, R f f'
  mul : ∀ f f' g g', R f f' → R g g' → R (f * g) (f' * g')
  pow : ∀ f f', R f f' → ((∃ y : F, f = y ^ n) ↔ ∃ y' : F', f' = y' ^ n)

def AdditiveGroupProposition : Prop :=
  ∀ (k W : Type) [Field k] [IsAlgClosed k] (p s : ℕ) [CharP k p], p.Prime → 1 ≤ s →
    ∀ [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W] (T : W ≃+ W),
      (∀ (c : k) (v : W), T (c • v) = c ^ (p ^ s) • T v) → ∃ v : W, v ≠ 0 ∧ T v = v

def InfinitelyManyPlaces : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    Infinite (HPlace k F)

end G
end PadicSections
