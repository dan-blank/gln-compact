module
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Defs
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp.Cartan
open Module AbcVojtaHyperbolicity Filter

def place (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

end AbcNumberFields.V.Sharp.Cartan
