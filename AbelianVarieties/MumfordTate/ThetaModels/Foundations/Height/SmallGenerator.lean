import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Computability.ClosureRules

section

open Module NumberField IntermediateField
open scoped WithZero
noncomputable section
namespace Abc.HeightBound

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

end Abc.HeightBound

end

end
