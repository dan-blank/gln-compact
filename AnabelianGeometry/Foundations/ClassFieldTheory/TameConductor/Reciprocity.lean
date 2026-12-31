import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Lemmas
import AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.TwistLemmas
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def TameConductorDescent : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (xi : HE.GK K →* (PadicAlgCl l)ˣ), IsOpen ((xi.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, xi g ^ n = 1) →
  ∀ (M' : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M' ch →
    GalOf pi M' ch xi →
  ∀ x ∈ M', (∀ u : Ide ka K, IsLocU x u → ch u = 1) →
  ∀ w : ValuationSubring (HE.Cl K), HE.below w = x.1 → ∀ i, HE.InertAt i w → xi i = 1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
