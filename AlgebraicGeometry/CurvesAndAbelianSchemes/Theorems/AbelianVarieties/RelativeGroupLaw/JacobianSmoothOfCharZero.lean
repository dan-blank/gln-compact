import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedCharZero
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_smooth_of_charZero


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (k : Type) [Field k] [CharZero k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    Smooth g := by
  let : GrpObj (Over.mk g) := L.grpObjOverMk
  have : IsReduced G := GoodReductionJacobian.RelativeGroupLaw.isReduced_of_charZero k g L
  have : GeometricallyReduced g := AlgebraicGeometry.geometricallyReduced_of_isReduced_of_charZero k g
  exact AlgebraicGeometry.smooth_of_grpObj g
end S_GoodReductionJacobian_RelativeGroupLaw_smooth_of_charZero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.smooth_of_charZero
    (k : Type) [Field k] [CharZero k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    Smooth g := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_smooth_of_charZero.solution
end
