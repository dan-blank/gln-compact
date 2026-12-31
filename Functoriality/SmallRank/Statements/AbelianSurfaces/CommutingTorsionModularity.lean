import Functoriality.SmallRank.Statements.CuspForms.Statement
open CategoryTheory AlgebraicGeometry Polynomial NumberField
open scoped MonObj Obj
attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
noncomputable section
namespace AbelianSurfaceEndomorphismCase

instance instFactPrimeValNat_functoriality (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
end AbelianSurfaceEndomorphismCase
