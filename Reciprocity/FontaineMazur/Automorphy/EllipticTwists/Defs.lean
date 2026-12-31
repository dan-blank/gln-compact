import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Statement
import Reciprocity.FontaineMazur.Automorphy.Conditional.Main

noncomputable section

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

variable {F : Type} [Field F] [NumberField F]

def traces (Z : Completion.System F) (v : Place F) : ℂ := (Z v).sum

def IsAutomorphic (bad : Finset ℕ) (Z : Completion.System F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (f : ι → RamanujanSelberg.Form F), ∀ v : Place F, v.residueChar ∉ bad →
    (∀ i, RamanujanSelberg.Sat v (f i).φ (satake (f i) v)) ∧ Z v = ∑ i, satake (f i) v ∧ ∀ z ∈ Z v, ‖z‖ = 1

variable (F) in
def restriction (Y : Completion.System ℚ) : Completion.System F := fun v => (Y (v.under (𝓞 ℚ))).map (· ^ residueDegree v)

variable (F) in
def ramifiedPrimes : Finset ℕ := (discr F).natAbs.primeFactors

def inducedTrace {R : Type} [AddCommMonoid R] (x : Place F → R) (p : ℕ) : R := ∑ v ∈ primesAbove F {p} with residueDegree v = 1, x v

variable (W : WeierstrassCurve (𝓞 F))

end FontaineMazurTheory.Automorphy.EllipticTwists
