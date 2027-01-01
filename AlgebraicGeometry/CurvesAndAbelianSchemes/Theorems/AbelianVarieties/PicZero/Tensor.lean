import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_InPicZero_tensor


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) {M N : A.Modules} (hM : InPicZero f L M) (hN : InPicZero f L N) :
    InPicZero f L (M ⊗ N) := by
  refine ⟨Scheme.Modules.IsInvertible.tensor_monoidalV2 hM.1 hN.1, fun x => ?_⟩
  obtain ⟨eM⟩ := hM.2 x
  obtain ⟨eN⟩ := hN.2 x
  exact ⟨Scheme.Modules.pullbackTensorObjIso (L.translate x) M N ≪≫ (eM ⊗ᵢ eN)⟩
end S_AlgebraicGeometry_Polarisation_InPicZero_tensor
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.InPicZero.tensor
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) {M N : A.Modules} (hM : InPicZero f L M) (hN : InPicZero f L N) :
    InPicZero f L (M ⊗ N) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_InPicZero_tensor.solution
end
