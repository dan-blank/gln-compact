module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AbelianVariety (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AbelianVariety.grp AbelianVariety.proper AbelianVariety.integral

namespace AbelianVariety

variable {F : Type} [Field F]

abbrev specOver {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : AbelianVariety F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def points (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (specOver i ⟶ A.toOver)

open MonObj in
instance (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.points i) :=
  inferInstanceAs (AddCommGroup (Additive (specOver i ⟶ A.toOver)))

def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AbelianVariety F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField

instance (A : AbelianVariety F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : AbelianVariety F) : Algebra F A.functionField :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

end AbelianVariety

end AbcNumberFields.ThetaHeights
