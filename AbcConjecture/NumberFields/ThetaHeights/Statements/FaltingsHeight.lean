module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Height Module IsDedekindDomain MvPolynomial

variable {g : ℕ}

structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0

end AbcNumberFields.ThetaHeights
