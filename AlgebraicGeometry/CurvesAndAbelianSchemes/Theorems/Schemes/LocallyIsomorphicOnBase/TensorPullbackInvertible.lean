import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidal
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_tensor_pullback_of_isInvertible


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Polarisation"

universe u

theorem solution
    {B : Type u} [CommRing B] {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of B))
    (L : P.Modules) (N : (Spec (CommRingCat.of B)).Modules) (hN : Scheme.Modules.IsInvertible N) :
    LocIsoOnBase q (L ⊗ (Scheme.Modules.pullback q).obj N) L := by
  intro s
  obtain ⟨U, hsU, ⟨eU⟩⟩ := hN.exists_trivialization s
  refine ⟨U, hsU, ?_⟩

  have hfact : (q ⁻¹ᵁ U).ι ≫ q = (q ∣_ U) ≫ U.ι := (morphismRestrict_ι q U).symm
  have e : (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback q).obj N) ≅
      SheafOfModules.unit (q ⁻¹ᵁ U).toScheme.ringCatSheaf :=
    (Scheme.Modules.pullbackComp _ _).app N ≪≫
    (Scheme.Modules.pullbackCongr hfact).app N ≪≫
    ((Scheme.Modules.pullbackComp _ _).app N).symm ≪≫
    (Scheme.Modules.pullback (q ∣_ U)).mapIso eU ≪≫
    Scheme.Modules.pullbackUnitIso (q ∣_ U)
  exact ⟨AlgebraicGeometry.Scheme.Modules.pullbackTensorObjIso (q ⁻¹ᵁ U).ι L ((Scheme.Modules.pullback q).obj N) ≪≫
    whiskerLeftIso ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj L) e ≪≫ ρ_ _⟩
end S_AlgebraicGeometry_Polarisation_locIsoOnBase_tensor_pullback_of_isInvertible
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Polarisation

universe u

theorem AlgebraicGeometry.Polarisation.locIsoOnBase_tensor_pullback_of_isInvertible
    {B : Type u} [CommRing B] {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of B))
    (L : P.Modules) (N : (Spec (CommRingCat.of B)).Modules) (hN : Scheme.Modules.IsInvertible N) :
    LocIsoOnBase q (L ⊗ (Scheme.Modules.pullback q).obj N) L := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_tensor_pullback_of_isInvertible.solution
end
