import AnabelianGeometry.Foundations.Algebra.SaturatedModules.PrimitivePolynomials

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

def PrimeComplP (hX : X.IsFrobeniusLevelData) : Submonoid X.A where
  carrier := {s | s ∉ X.pA}
  one_mem' := by
    show (1 : X.A) ∉ X.pA
    rw [mem_pA_iff_red_eq_zero X hX, map_one]
    exact one_ne_zero
  mul_mem' := by
    intro a b ha hb hab
    rcases (isPrime_ideal_of_isFrobeniusLevelData X hX).mem_or_mem hab with h | h
    · exact ha h
    · exact hb h

abbrev LocalizationAtP (hX : X.IsFrobeniusLevelData) : Type := Localization (X.PrimeComplP hX)

example (hX : X.IsFrobeniusLevelData) : Algebra X.Wk (X.LocalizationAtP hX) := inferInstance
example (hX : X.IsFrobeniusLevelData) : IsScalarTower X.Wk X.A (X.LocalizationAtP hX) := inferInstance

end FrobeniusLevelData
end Hzk
end G
end PadicSections
