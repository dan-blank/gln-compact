import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.CubeBasePointFree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.TheoremOfTheSquare
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.FiniteMorphismToProj
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.MorphismFromSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteIsomorphismInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianGeometricallyIntegralOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteDivisorStabilizer
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_finiteBySections_of_iso_tensorPow_three_of_finite_kernelPts_of_finrank_pos


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TopologicalSpace"

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace QFAmple3Sol

theorem geometricallyConnected_of_geometricallyIntegral {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyIntegral f] :
    GeometricallyConnected f := by
  have h : geometrically (IrreducibleSpace ·) f := by
    rw [← GeometricallyIrreducible.eq_geometrically]; infer_instance
  refine ⟨fun K _ y Z fst snd hp => ?_⟩
  have : IrreducibleSpace Z := h y fst snd hp
  infer_instance

theorem exists_unitHom_ne_zero {X : Scheme.{0}} (M : X.Modules) (m : Γ(M, ⊤)) (hm : m ≠ 0) :
    ∃ θ : 𝟙_ X.Modules ⟶ M, θ ≠ 0 := by
  let s : M.sections := PresheafOfModules.sectionsMk (fun U => M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m)
    (fun U V i => by
      change M.presheaf.map i (M.presheaf.map (homOfLE _).op m) = M.presheaf.map (homOfLE _).op m
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl)
  refine ⟨(SheafOfModules.unitHomEquiv M).symm s, fun h => hm ?_⟩
  have hl : s.val (Opposite.op ⊤) = m := by
    change M.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op m = m
    have : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)) = 𝟙 _ := Subsingleton.elim _ _
    rw [this]
    simp
  have e1 : s = (SheafOfModules.unitHomEquiv M) ((SheafOfModules.unitHomEquiv M).symm s) :=
    (Equiv.apply_symm_apply _ _).symm
  rw [h] at e1
  have e2 := congrArg (fun t : SheafOfModules.sections M => t.val (Opposite.op ⊤)) e1
  have e3 : ((SheafOfModules.unitHomEquiv M) (0 : 𝟙_ X.Modules ⟶ M)).val (Opposite.op ⊤) =
      ((0 : 𝟙_ X.Modules ⟶ M).val.app (Opposite.op ⊤)) (1 : X.ringCatSheaf.val.obj (Opposite.op ⊤)) :=
    SheafOfModules.unitHomEquiv_apply_coe _ _ _
  rw [← hl]
  refine (e2.trans e3).trans ?_
  rfl

end QFAmple3Sol

open QFAmple3Sol in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow 3) :
    𝓝.FiniteBySections f := by

  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  let : GrpObj (Over.mk f) := L.grpObjOverMk
  have : IsProper (Over.mk f : Over (Spec (CommRingCat.of k))).hom := ‹IsProper f›
  have : GeometricallyIntegral (Over.mk f : Over (Spec (CommRingCat.of k))).hom := ‹GeometricallyIntegral f›
  have : IsCommMonObj (Over.mk f) := isCommMonObj_of_isProper_of_geometricallyIntegral (Over.mk f)
  have hgc : GeometricallyConnected f := geometricallyConnected_of_geometricallyIntegral f

  have hsq := fun x y =>
    AlgebraicGeometry.Scheme.Modules.forall_nonempty_pullback_translate_tensor_iso_monoidalV2 k f hA.smooth hA.proper hgc
      𝓜 h𝓜 x y

  obtain ⟨m, hm⟩ : ∃ m : Γ(𝓜, ⊤), m ≠ 0 := by
    let : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    let : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    have : Nontrivial Γ(𝓜, ⊤) := Module.nontrivial_of_finrank_pos hpos
    exact exists_ne 0
  obtain ⟨θ, hθ⟩ := exists_unitHom_ne_zero 𝓜 m hm

  obtain ⟨N, σ, U, hU, hfr⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso_monoidalV2
      k f 𝓜 h𝓜 hsq θ hθ
  obtain ⟨𝔓, -, -⟩ := AlgebraicGeometry.Scheme.Modules.exists_projPresentation_of_iSup_eq_top f (𝓜.tensorPow 3) N σ U hU
    (fun i V hV => hfr i le_top hV)

  have hstab := AlgebraicGeometry.Polarisation.finite_setOf_forall_pullbackSection_eq_zero_iff_of_finite_kernelPts
    k f L hA 𝓜 h𝓜 hK θ hθ

  have hF : IsFinite 𝔓.toProj :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.isFinite_toProj_of_finite_setOf_forall_pullbackSection_eq_zero_iff_monoidalV2
      k f 𝓜 h𝓜 hsq θ hstab 𝔓
  exact AlgebraicGeometry.Scheme.Modules.FiniteBySections.of_iso e.symm ⟨N, 𝔓, hF⟩
end S_AlgebraicGeometry_Polarisation_finiteBySections_of_iso_tensorPow_three_of_finite_kernelPts_of_finrank_pos
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.finiteBySections_of_iso_tensorPow_three_of_finite_kernelPts_of_finrank_pos
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow 3) :
    𝓝.FiniteBySections f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finiteBySections_of_iso_tensorPow_three_of_finite_kernelPts_of_finrank_pos.solution
end
