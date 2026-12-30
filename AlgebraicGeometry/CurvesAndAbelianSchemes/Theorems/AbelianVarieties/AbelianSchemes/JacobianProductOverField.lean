import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawProduct
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
section
namespace FermatProofs.S_GoodReductionJacobian_abelianSchemePropertyBundle_prodStr
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {K : Type u} [Field K] {B C : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of K)}
    {h : C ⟶ Spec (CommRingCat.of K)} (hB : AbelianSchemePropertyBundle K g)
    (hC : AbelianSchemePropertyBundle K h) :
    AbelianSchemePropertyBundle K (prodStr g h) := by
  have : Smooth g := hB.smooth
  have : Smooth h := hC.smooth
  have : IsProper g := hB.proper
  have : IsProper h := hC.proper
  have : GeometricallyIntegral g := hB.geometricallyIntegral
  have : GeometricallyIntegral h := hC.geometricallyIntegral
  have : IrreducibleSpace C := GeometricallyIrreducible.irreducibleSpace_of_subsingleton h
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  have : IrreducibleSpace ↥(pullback g h) := inferInstance
  obtain ⟨GB⟩ := hB.hasGroupLaw
  obtain ⟨GC⟩ := hC.hasGroupLaw
  refine ⟨inferInstance, inferInstance, fun s => ?_, ⟨GB.prod GC⟩⟩
  have hs : (prodStr g h).base ⁻¹' {s} = Set.univ :=
    Set.eq_univ_of_forall fun a => Subsingleton.elim _ _
  rw [hs, ← connectedSpace_iff_univ]
  infer_instance
end S_GoodReductionJacobian_abelianSchemePropertyBundle_prodStr
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.abelianSchemePropertyBundle_prodStr
    {K : Type u} [Field K] {B C : Scheme.{u}} {g : B ⟶ Spec (CommRingCat.of K)}
    {h : C ⟶ Spec (CommRingCat.of K)} (hB : AbelianSchemePropertyBundle K g)
    (hC : AbelianSchemePropertyBundle K h) :
    AbelianSchemePropertyBundle K (prodStr g h) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_abelianSchemePropertyBundle_prodStr.solution
end
