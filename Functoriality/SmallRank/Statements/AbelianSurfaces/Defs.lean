import Functoriality.SmallRank.Statements.CuspForms.Statement
open CategoryTheory AlgebraicGeometry NumberField Polynomial Filter
open scoped MonObj Obj
noncomputable section
namespace AbelianSurfaceDefinitions

abbrev S : Scheme := Spec (.of ℚ)
variable (A : Over S) [GrpObj A]

variable {A}

end AbelianSurfaceDefinitions
