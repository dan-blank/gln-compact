import Functoriality.SmallRank.NumberFields.Landherr.UnimodularBinaryForms
import Functoriality.SmallRank.NumberFields.Landherr.ReducedCharacteristicPolynomial

open scoped NumberField TensorProduct ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.LandherrPencil

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) {w : Pl E}

def J (w : Pl E) (y : B) : Prop := (1 : Ew E w) ⊗ₜ[E] y ∈ Z.F.O w

theorem J.mul {y y' : B} (h : J Z w y) (h' : J Z w y') : J Z w (y * y') := by
  simpa [J] using mul_mem h h'
theorem J.add {y y' : B} (h : J Z w y) (h' : J Z w y') : J Z w (y + y') := by
  simpa [J, TensorProduct.tmul_add] using add_mem h h'
theorem J.smul (hw : w ∉ S) {c : E} (hc : w.valuation E c ≤ 1) {y : B} (h : J Z w y) : J Z w (c • y) := by
  simpa [J] using smul_mem_localOrder Z hw hc h
end UnitaryTraceComparison.LandherrPencil
