import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.ThetaGroup
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_eq_one_of_isScalarElt_one

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm"

noncomputable section

namespace ScalSec
set_option backward.isDefEq.respectTransparency false

section const
variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))

theorem eq_id_of_isConstScalar_one {M : A.Modules} {σ : M ⟶ M} (hσ : IsConstScalar f σ 1) : σ = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  have h := hσ U s
  rw [map_one, map_one, map_one, one_smul] at h
  exact h

variable (L : RelativeGroupLaw k f) (hc : L.IsCommutative)

theorem fib_mapId_inv_app (M : A.Modules) :
    (Scheme.Modules.fibration.mapId ⟨Opposite.op A⟩).inv.toNatTrans.app M = (Scheme.Modules.pullbackId A).inv.app M := by
  simp [Scheme.Modules.fibration, Scheme.Modules.pseudofunctor, Pseudofunctor.comp, Bicategory.Adj.forget₁,
    LocallyDiscrete.mkPseudofunctor]

theorem hom_eq_id (M : A.Modules) (u : modulePair (A := A) M ⟶ modulePair (A := A) M) (hB : u.base = 𝟙 A)
    (exists_place_above₆ : u.fiber = (Scheme.Modules.pullbackId A).inv.app M ≫ (Scheme.Modules.pullbackCongr hB).inv.app M) :
    u = 𝟙 _ := by
  obtain ⟨B, φ⟩ := u
  change B = 𝟙 A at hB
  subst hB
  change φ = _ at exists_place_above₆
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
  simp only [eqToHom_refl, Category.comp_id, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, modulePair_base,
    modulePair_fiber, fib_mapId_inv_app]
  rw [exists_place_above₆]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app]
  erw [Category.comp_id]

theorem eq_one_of_isScalarElement_one (M : A.Modules) (g : thetaGroup f L hc M)
    (hg : thetaGroup.IsScalarElement f L hc M g 1) : g = 1 := by
  obtain ⟨hpt, hσ⟩ := hg
  have hB := thetaGroup.base_eq_id_of_pt_eq_one f L hc M g hpt
  have hread : thetaGroup.unitReading M hB = 𝟙 M := eq_id_of_isConstScalar_one f hσ
  have exists_place_above₆ : g.1.1.hom.fiber =
      (Scheme.Modules.pullbackId A).inv.app M ≫ (Scheme.Modules.pullbackCongr hB).inv.app M := by
    have h2 : thetaGroup.unitReading M hB ≫ (Scheme.Modules.pullbackId A).inv.app M ≫
        (Scheme.Modules.pullbackCongr hB).inv.app M = g.1.1.hom.fiber := by
      simp only [thetaGroup.unitReading, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
      erw [Category.comp_id]
    rw [← h2, hread, Category.id_comp]
  have h1 : g.1.1 = Iso.refl _ := Iso.ext (hom_eq_id M g.1.1.hom hB exists_place_above₆)
  apply Subtype.ext
  exact Prod.ext h1 hpt

end const
end ScalSec

end

theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (M : A.Modules)
    (g : thetaGroup f L hc M) (h : thetaGroup.IsScalarElement f L hc M g 1) :
    g = 1 :=
  ScalSec.eq_one_of_isScalarElement_one f L hc M g h
end S_AlgebraicGeometry_RiemannForm_thetaGroup_eq_one_of_isScalarElt_one
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.thetaGroup.eq_one_of_isScalarElement_one
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (M : A.Modules)
    (g : thetaGroup f L hc M) (h : thetaGroup.IsScalarElement f L hc M g 1) :
    g = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_thetaGroup_eq_one_of_isScalarElt_one.solution
end
