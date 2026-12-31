import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.S

noncomputable section

def R1b : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → rk C (A ∪ B) = rk C B

def R1c : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    rk C (A ∪ B) = rk C B + rk (IntermediateField.adjoin C B) A

def R1d : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), rk C' A ≤ rk C A

def R1e : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, rk C (x '' S) = rk C (y '' S)

end

end ZilberPinkModular.S
