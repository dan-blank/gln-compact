import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AbelJacobiFamily
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.RiemannRochGenusConstant
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.StructureSheafCohomologyRank
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_finrank_H0_unit_fibre_eq_one

section FibreStructureSheafH0

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_finrank_H0_unit_fibre_eq_one.AlgebraicGeometry AlgebraicGeometry.RelPicard FermatProofs.S_AlgebraicGeometry_RelPicard_finrank_H0_unit_fibre_eq_one.AlgebraicGeometry.RelPicard"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "SmoothOfRelativeDimension IsProper GeometricallyIntegral.geometrically_isIntegral GeometricallyIntegral Spec IsIntegral Scheme geometrically Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "toProdSpec toProdSpec_fst fst_toProdSpec"
namespace H0UnitAux
p2m_open "AlgebraicGeometry.RelPicard AlgebraicGeometry"

theorem finrank_H0_unit_fibre_eq_one'
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (𝒱 : (pullback c s).TwoAffineOpenCover) :
    Module.finrank k (𝒱.sectionsOf (pullback.snd c s) (𝟙_ (pullback c s).Modules)).H0 = 1 := by

  have : IsIntegral (pullback c s) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback c s)

  obtain ⟨G, hG⟩ := FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover.solution
    k (pullback.snd c s) 𝒱

  exact (Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one
    k (pullback.snd c s) G (fun L _ _ M eM hM Kc g' hRR =>
      hG k (𝟙 _) L M
        (eM ≪≫ ⟨toProdSpec (pullback.snd c s), pullback.fst _ _, toProdSpec_fst _, fst_toProdSpec _⟩)
        (by rw [Iso.trans_hom, Category.assoc]
            erw [pullback.lift_snd]
            exact hM) Kc g' hRR) 𝒱).2

end AlgebraicGeometry.RelPicard.H0UnitAux

open CategoryTheory CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_RelPicard_finrank_H0_unit_fibre_eq_one.AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (𝒱 : (pullback c s).TwoAffineOpenCover) :
    Module.finrank k (𝒱.sectionsOf (pullback.snd c s) (𝟙_ (pullback c s).Modules)).H0 = 1 :=
  AlgebraicGeometry.RelPicard.H0UnitAux.finrank_H0_unit_fibre_eq_one' c k s 𝒱

end
end FibreStructureSheafH0
end S_AlgebraicGeometry_RelPicard_finrank_H0_unit_fibre_eq_one
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
theorem AlgebraicGeometry.RelPicard.finrank_H0_unit_fibre_eq_one
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (𝒱 : (pullback c s).TwoAffineOpenCover) :
    Module.finrank k (𝒱.sectionsOf (pullback.snd c s) (𝟙_ (pullback c s).Modules)).H0 = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_finrank_H0_unit_fibre_eq_one.solution
end
