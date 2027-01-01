import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.GenusUniqueness
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldIsCurve
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldFinitelyGenerated
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.ConstantsOfRationalPlace
namespace FermatProofs.CurveModelGenusUniqueness


universe u v

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem solution
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) {Kc : Divisor K L} {g : ℕ}
    (hRR : ∀ D : Divisor K L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = functionFieldGenus K L := by
  have : IsCurveOver K L :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one M.toBase M.functionFieldEquiv
      M.functionFieldEquiv_algebraMap
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : LocallyOfFiniteType M.toBase := inferInstance
  have : Algebra.EssFiniteType K L := by
    let := M.functionFieldAlgebra
    have : Algebra.EssFiniteType K M.C.functionField := essFiniteType_functionField M.toBase
    exact Algebra.EssFiniteType.of_surjective M.functionFieldAlgEquiv.symm.toAlgHom M.functionFieldAlgEquiv.symm.surjective

  have : JacobsonSpace M.C := LocallyOfFiniteType.jacobsonSpace M.toBase
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := M.C)) isClosed_univ.isLocallyClosed
  have hC : ConstantsAreBase K L :=
    constantsAreBase_of_deg_eq_one (M.placeOfPoint ⟨x, hx⟩)
      (IsCurveOver.deg_eq_one_of_isAlgClosed _)
  exact eq_functionFieldGenus_of_forall_ell_sub_ell_eq hC hRR
end CurveModelGenusUniqueness
end FermatProofs
section

universe u v

open CategoryTheory AlgebraicGeometry open AlgebraicCurve hiding eq_functionFieldGenus_of_forall_ell_sub_ell_eq
theorem AlgebraicCurve.CurveModel.eq_functionFieldGenus_of_forall_ell_sub_ell_eq
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) {Kc : Divisor K L} {g : ℕ}
    (hRR : ∀ D : Divisor K L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = functionFieldGenus K L := by p2m_exact_reverting @_root_.FermatProofs.CurveModelGenusUniqueness.solution
end
