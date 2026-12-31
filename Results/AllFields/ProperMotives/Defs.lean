import Mathlib.GroupTheory.OrderOfElement


namespace MainClauses.ArithmeticGeometry.Complete

def IsPeriodic {M : Type*} [Monoid M] (e : M) : Prop := (Set.range fun n : ℕ => e ^ n).Finite

end MainClauses.ArithmeticGeometry.Complete
