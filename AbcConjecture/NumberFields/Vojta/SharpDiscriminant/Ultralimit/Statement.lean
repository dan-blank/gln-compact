module
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Defs
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp.Limit
open NumberField Module AbcVojtaHyperbolicity Filter MvPolynomial

def PrimePlaces : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = absAt (some (e w)) x

end AbcNumberFields.V.Sharp.Limit
