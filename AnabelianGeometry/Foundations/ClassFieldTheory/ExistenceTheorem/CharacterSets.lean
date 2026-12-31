import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.TameUnramifiedSplitting

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def HeckeCharacterSetTrivialAt (l : ℕ) [Fact l.Prime] (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (n : ℕ) :
    Set (Ide ka K →* (PadicAlgCl l)ˣ) :=
  {ch | IsHecke M ch ∧ TrivAt x0 ch ∧ ∀ x, ch x ^ n = 1}

def ChebotarevGaloisCharacterUnique : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (et et' : HE.GK K →* (PadicAlgCl l)ˣ), GalOf pi M ch et → GalOf pi M ch et' → et = et'

end FunctionFieldLFunctionRoots
end G
end PadicSections
