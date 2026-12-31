import AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five

open CategoryTheory AlgebraicGeometry MonObj

structure AbVar (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbVar.grp AbVar.proper AbVar.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : AbVar F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

end

end Five
