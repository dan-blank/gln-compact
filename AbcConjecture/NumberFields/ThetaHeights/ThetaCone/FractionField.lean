module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial Complex AbcNumberFields.Preliminaries₃

variable {g : ℕ}

def modularSub (g M : ℕ) : Subalgebra ℚ (BaseField g) :=
  (modularRing g M).map (IsScalarTower.toAlgHom ℚ (BaseRing g) (BaseField g))

def modularField (g M : ℕ) : Subfield (BaseField g) :=
  Subfield.closure (modularSub g M : Set (BaseField g))

end AbcNumberFields.ThetaHeights
