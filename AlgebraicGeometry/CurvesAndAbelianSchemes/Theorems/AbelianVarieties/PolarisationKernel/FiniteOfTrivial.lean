import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_finite_of_kernelTrivial


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hK : KernelTrivial f L 𝓛) :
    (kernelPts f L 𝓛).Finite := by
  apply Set.Finite.subset (Set.finite_singleton (L.one (𝟙 (Spec (CommRingCat.of k)))))
  intro x hx
  rw [Set.mem_singleton_iff]
  apply hK k (𝟙 _) x
  exact (isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit k f L 𝓛 h𝓛 k (𝟙 _) x).mp hx
end S_AlgebraicGeometry_Polarisation_kernelPts_finite_of_kernelTrivial
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM

theorem AlgebraicGeometry.Polarisation.kernelPts_finite_of_kernelTrivial
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hK : KernelTrivial f L 𝓛) :
    (kernelPts f L 𝓛).Finite := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_finite_of_kernelTrivial.solution
end
