module

public import AbcConjecture.Foundations.Heights.Transfer.Height
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
abbrev ResidueFiltrationFamily := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
variable {S} {x z : S.X} {w w' w'' : S.ResidueFiltrationFamily}

end Setup

end AbcFoundations.Heights
