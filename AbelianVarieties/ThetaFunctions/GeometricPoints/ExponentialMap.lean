import AbelianVarieties.ThetaFunctions.GeometricPoints.Defs

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Five
open scoped DualNumber Polynomial
variable {K F : Fld}
section Neron

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

variable [NumberField F] [NumberField K]
end Neron

variable [NumberField F]
end ThetaGeometricPoints
