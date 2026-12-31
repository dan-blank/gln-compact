import Mathlib
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.EquivariantChoice
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  (Z : Setup n B C S) (A : Arch n (E := E) B) (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E)
  (f : FiniteAdelicUnitaryGroup₄ B C → ℂ)

def fl (y : A.I → G n) (i : A.I) : G n := if i = i₀ then -y i else y i
variable {A b N i₀} {γ h d : Bˣ}
end UnitaryTraceComparison.G1
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  (Z : Setup n B C S) (A : Arch n (E := E) B) (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E)
  (f : FiniteAdelicUnitaryGroup₄ B C → ℂ)

theorem rat_inj : Function.Injective (rationalToFiniteAdelicUnits : Bˣ →* FiniteAdelicUnits E B) := fun _ _ h =>
  Units.ext (incl_inj (congrArg Units.val h))
end G1
open G1

end UnitaryTraceComparison
end
end
