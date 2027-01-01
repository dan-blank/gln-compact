import Mathlib
import AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement

namespace PadicSections
namespace G

open B

theorem functionDegree_algebraMap_eq_finrank_mul {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] (x : F) :
    FunctionFieldElementDegree k E (algebraMap F E x) = Module.finrank F E * FunctionFieldElementDegree k F x := by
  unfold FunctionFieldElementDegree
  let K0 := IntermediateField.adjoin k ({x} : Set F)
  let φ : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  have hE' : IntermediateField.adjoin k ({algebraMap F E x} : Set E) = K0.map φ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE']
  have h1 : Module.finrank K0 E = Module.finrank (K0.map φ) E :=
    Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K0 φ).toRingEquiv
      (RingEquiv.refl E) (by ext a; rfl)
  rw [← h1, ← Module.finrank_mul_finrank K0 F E, mul_comm]

end G
end PadicSections
