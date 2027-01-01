import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.Curves.Specialization.GeneratorDegree

noncomputable section

namespace PadicSections
namespace G
namespace PlaneCurveSecondGenerator

open Polynomial PlaneCurveGeneratorDegree

variable {k0 L0 : Type} [Field k0] [Field L0] [Algebra k0 L0]

theorem funField (hk : IsAlgClosed k0) (t y : L0) (G : k0[X][X]) (hG : G ≠ 0)
    (ht : Transcendental k0 t)
    (hr : G.eval₂ (Polynomial.eval₂RingHom (algebraMap k0 L0) t) y = 0)
    (htop : IntermediateField.adjoin k0 ({t, y} : Set L0) = ⊤) : B.IsFunField k0 L0 := by
  classical
  refine ⟨⟨{t, y}, by rw [Finset.coe_insert, Finset.coe_singleton]; exact htop⟩, ⟨t, ht, ?_⟩, ?_⟩
  · have h := (fin_le t y G ht hG hr htop).2.2.1
    unfold UltralimitFunctionField.functionDegree₂ at h
    have : Module.Finite (IntermediateField.adjoin k0 ({t} : Set L0)) L0 :=
      Module.finite_of_finrank_pos h
    exact Algebra.IsAlgebraic.of_finite _ _
  · intro a ha
    exact minpoly.mem_range_of_degree_eq_one k0 a
      (IsAlgClosed.degree_eq_one_of_irreducible k0 (minpoly.irreducible ha.isIntegral))

end PlaneCurveSecondGenerator
end G
end PadicSections
