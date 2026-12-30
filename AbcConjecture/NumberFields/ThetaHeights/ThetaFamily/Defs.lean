module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.TotalSpace
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs
public import AbcConjecture.NumberFields.Preliminaries.Algebra.DerivationFraction
public import AbcConjecture.NumberFields.Preliminaries.Algebra.FractionField
public import AbcConjecture.NumberFields.Preliminaries.Projective.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

abbrev TotalField (g : ℕ) : Type := FractionField (TotalRing g)

instance : Algebra ℂ (TotalField g) := FractionField.algebraOfAlgebra ℂ (TotalRing g)

instance : IsScalarTower ℂ (TotalRing g) (TotalField g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (TotalField g) := charZero_of_injective_algebraMap (algebraMap ℂ (TotalField g)).injective

def baseElement (g : ℕ) : BaseRing g →ₐ[ℂ] TotalField g :=
  (IsScalarTower.toAlgHom ℂ (TotalRing g) (TotalField g)).comp (baseToTotal g)

theorem baseElement_injective : Function.Injective (baseElement g) :=
  (IsFractionRing.injective (TotalRing g) (TotalField g)).comp baseToTotal_injective

def baseFieldMap (g : ℕ) : FractionRing (BaseRing g) →+* TotalField g :=
  IsFractionRing.lift (g := (baseElement g).toRingHom) baseElement_injective

def familyCoordinate (M : ℕ) (c : Characteristic g M) : TotalField g :=
  algebraMap (TotalRing g) (TotalField g) (thetaCoordinate M c)

end AbcNumberFields.ThetaHeights
