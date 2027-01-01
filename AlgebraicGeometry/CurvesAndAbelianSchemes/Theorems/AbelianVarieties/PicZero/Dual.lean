import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_InPicZero_dual


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) {M : A.Modules} (hM : InPicZero f L M) :
    InPicZero f L (Scheme.Modules.dual M) := by
  obtain ⟨hinv, htr⟩ := hM
  refine ⟨(AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hinv).1, fun x => ?_⟩
  obtain ⟨e1⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 (L.translate x) hinv
  obtain ⟨e2⟩ := htr x
  exact ⟨e1 ≪≫ ((MonoidalClosed.internalHom (C := A.Modules)).mapIso e2.symm.op).app (𝟙_ A.Modules)⟩
end S_AlgebraicGeometry_Polarisation_InPicZero_dual
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.InPicZero.dual
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) {M : A.Modules} (hM : InPicZero f L M) :
    InPicZero f L (Scheme.Modules.dual M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_InPicZero_dual.solution
end
