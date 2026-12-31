import AbelianVarieties.ThetaFunctions.Assembly.Lemmas
import AbelianVarieties.ThetaFunctions.GeometricPoints.AlgebraicMapDefs
import AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChangeMorphism
import AbelianVarieties.ThetaFunctions.Parts.Part01
import AbelianVarieties.ThetaFunctions.Galois.PowerFixes
import AbelianVarieties.ThetaFunctions.GeometricPoints.BaseChange

namespace ThetaGeometricPoints

open Five CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace MorphismImage

variable {K : Fld}

theorem reduced_tensor (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L Qb) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (specMap (algebraMap K Qb)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := reduced_tensor (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L Qb).hom

instance : Flat (specMap (algebraMap K Qb)) := inferInstance

instance : Surjective (specMap (algebraMap K Qb)) := inferInstance

variable {A B : AbVar K} {φ : Geo A →+ Geo B}

end MorphismImage

end ThetaGeometricPoints
