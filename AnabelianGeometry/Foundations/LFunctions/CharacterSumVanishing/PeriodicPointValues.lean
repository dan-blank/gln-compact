import Mathlib
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.Ordinarity.Automorphisms.CanonicalClassInvariant

noncomputable section

namespace PadicSections
namespace G
namespace FiniteOrbitPeriodicity

open B V Function

structure FrobeniusTwistData₂ (kb F : Type) [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] where
  s : ConstantPreservingAut₃ kb F
  Q : ℕ
  hQ2 : 2 ≤ Q
  hQ0 : (Q : kb) = 0
  frob : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q
  add_pow_frobenius : ∀ a b : kb, (a + b) ^ Q = a ^ Q + b ^ Q
  fin : IsFunField kb F
  g : ℕ
  gen : IsGenus kb F g
  T : Finset (HPlace kb F)
  Tst : ∀ V, HPlace.push s V ∈ T ↔ V ∈ T
  orbit_finite₂ : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite
  W0 : HPlace kb F
  hW0 : W0 ∈ T

variable {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F] (X : FrobeniusTwistData₂ kb F)

end FiniteOrbitPeriodicity
end G
end PadicSections
