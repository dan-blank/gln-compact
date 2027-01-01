import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

namespace PadicSections
namespace G

open B

theorem finrank_adjoin_simple_tower {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank (IntermediateField.adjoin k {x}) F * Module.finrank F E := by
  let K := IntermediateField.adjoin k {x}
  let f : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  have hK : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let i : K ≃+* IntermediateField.adjoin k {algebraMap F E x} :=
    ((IntermediateField.equivMap K f).trans (IntermediateField.equivOfEq hK)).toRingEquiv
  have h1 : Module.finrank K E = Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (by ext a; rfl)
  rw [← h1, ← Module.finrank_mul_finrank K F E]

end G
end PadicSections
