import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.TheoremOfTheSquare
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ConnectedOverAlgebraicallyClosed
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_translate_mul_tensor_iso


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped CategoryTheory.MonObj

noncomputable section

namespace TheoremOfSquareTranslates

theorem connectedSpace {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (hA : AbelianSchemePropertyBundle k f) : ConnectedSpace A := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of k)))
  have hs : f.base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
  have h := hA.connectedFibres s
  rw [hs] at h
  exact connectedSpace_iff_univ.mpr h

theorem left_one_mul_toUnit_comp {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (z : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    letI := L.grpObjOverMk
    (𝟙 (Over.mk f) * (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ schemeHomOverToOverHom z)).left = L.translate z := by
  let := L.grpObjOverMk
  have h := congrArg Subtype.val (L.overHomEquivSchemeHomOver_mul (Over.mk f) (𝟙 (Over.mk f))
    (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ schemeHomOverToOverHom z))
  have h1 : overHomEquivSchemeHomOver (Over.mk f) f (𝟙 (Over.mk f)) =
      (⟨𝟙 A, Category.id_comp f⟩ : SchemeHomOver f f) := Subtype.ext rfl
  have h2 : overHomEquivSchemeHomOver (Over.mk f) f
        (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ schemeHomOverToOverHom z) =
      (⟨f ≫ z.1, by rw [Category.assoc, z.2, Category.comp_id]⟩ : SchemeHomOver f f) := Subtype.ext rfl
  rw [h1, h2] at h
  exact h

end TheoremOfSquareTranslates

end

open TheoremOfSquareTranslates in

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty (
      (Scheme.Modules.pullback (L.translate (L.mul (𝟙 (Spec (CommRingCat.of k))) x y))).obj 𝓛 ⊗ 𝓛 ≅
      (Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗ (Scheme.Modules.pullback (L.translate y)).obj 𝓛) := by
  let : GrpObj (Over.mk f) := L.grpObjOverMk
  have : IsCommMonObj (Over.mk f) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr (fun t x y => hc t x y)
  have : IsProper f := hA.proper
  have : ConnectedSpace A := connectedSpace hA
  have hgc : GeometricallyConnected f :=
    AlgebraicGeometry.geometricallyConnected_of_isAlgClosed_of_isProper_of_connectedSpace k f
  let x' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f := schemeHomOverToOverHom x
  let y' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk f := schemeHomOverToOverHom y
  obtain ⟨SQ⟩ := Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2 k f
    hA.smooth hA.proper hgc 𝓛 h𝓛 x' y'
  have hxy : x' * y' = schemeHomOverToOverHom (L.mul (𝟙 (Spec (CommRingCat.of k))) x y) := by
    apply overHomToSchemeHomOver_injective
    rw [L.overHomToSchemeHomOver_mul, overHomToSchemeHomOver_schemeHomOverToOverHom,
      overHomToSchemeHomOver_schemeHomOverToOverHom, overHomToSchemeHomOver_schemeHomOverToOverHom]
  have hx := left_one_mul_toUnit_comp L x
  have hy := left_one_mul_toUnit_comp L y
  have hm : (𝟙 (Over.mk f) * (CartesianMonoidalCategory.toUnit (Over.mk f) ≫ (x' * y'))).left =
      L.translate (L.mul (𝟙 (Spec (CommRingCat.of k))) x y) := by
    rw [hxy]; exact left_one_mul_toUnit_comp L _
  have cg : ∀ {g g' : A ⟶ A}, g = g' →
      ((Scheme.Modules.pullback g).obj 𝓛 ≅ (Scheme.Modules.pullback g').obj 𝓛) :=
    fun h => (Scheme.Modules.pullbackCongr h).app 𝓛
  exact ⟨(cg hm ⊗ᵢ Iso.refl 𝓛).symm ≪≫ SQ.symm ≪≫ (cg hx ⊗ᵢ cg hy)⟩
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_translate_mul_tensor_iso
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_translate_mul_tensor_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    Nonempty (
      (Scheme.Modules.pullback (L.translate (L.mul (𝟙 (Spec (CommRingCat.of k))) x y))).obj 𝓛 ⊗ 𝓛 ≅
      (Scheme.Modules.pullback (L.translate x)).obj 𝓛 ⊗ (Scheme.Modules.pullback (L.translate y)).obj 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_translate_mul_tensor_iso.solution
end
