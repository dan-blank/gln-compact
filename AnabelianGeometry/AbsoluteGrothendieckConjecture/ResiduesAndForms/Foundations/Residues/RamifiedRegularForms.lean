import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.RationalPointResidues
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.IntegralForms

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem place_valuation_natCast_eq_one (V : Place k F) {n : ℕ} (hn : n ≠ 0) : V.1.valuation (n : F) = 1 := by
  have h : (n : F) = algebraMap k F (n : k) := by simp
  rw [h]
  exact places_val_const V (Nat.cast_ne_zero.2 hn)

theorem derivation_X_of_extendsRatFuncDeriv {D : Derivation k F F} (hD : ExtendsRatFuncDeriv D) :
    D (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
  rw [hD, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, derivative_X, map_one, map_one]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
