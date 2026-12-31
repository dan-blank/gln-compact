import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianBijectiveHomomorphismCharZero
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian"

open scoped CategoryTheory.MonObj

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul nsmul_succ nsmul_unit nsmul_natural IsTorsionPoint torsionSubset isTorsionPoint_unit idPoint schemeNsmul schemeNsmul_over schemeKer schemeKerStr IsCommutative mul_inv_cancel one_natural mul_assoc mul_one one mul_natural mk inv one_mul inv_mul_cancel mul grpObjOverMk overHomToSchemeHomOver_mul isCommMonObj_grpObjOverMk_iff_mul_comm"
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}

section ptsEquiv
variable (L : RelativeGroupLaw R f) (n : ℕ)

private abbrev _root_.GoodReductionJacobian.RelativeGroupLaw.schemeKerIncl : L.schemeKer n ⟶ J := pullback.fst _ _

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "schemeKerIncl"
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.schemeKerIncl_over : L.schemeKerIncl n ≫ f = L.schemeKerStr n := by
  have h1 : L.schemeKerIncl n ≫ L.schemeNsmul n =
      L.schemeKerStr n ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := pullback.condition
  have h2 : (L.schemeKerIncl n ≫ L.schemeNsmul n) ≫ f = L.schemeKerIncl n ≫ f := by
    rw [Category.assoc, L.schemeNsmul_over]
  rw [h1, Category.assoc, (L.one (𝟙 _)).2, Category.comp_id] at h2
  exact h2.symm

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "schemeKerIncl_over"
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.nsmul_coe_eq (x : SchemeHomOver t f) :
    (L.nsmul t n x).1 = x.1 ≫ L.schemeNsmul n :=
  _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian.RelativeGroupLaw.KerGrp.nsmul_coe L n t x

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul_coe_eq"
private def _root_.GoodReductionJacobian.RelativeGroupLaw.ptsToSchemeHomOver (a : SchemeHomOver t (L.schemeKerStr n)) : SchemeHomOver t f :=
  ⟨a.1 ≫ L.schemeKerIncl n, by rw [Category.assoc, L.schemeKerIncl_over, a.2]⟩

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsToSchemeHomOver"
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.ptsToSchemeHomOver_mem_torsionSubset (a : SchemeHomOver t (L.schemeKerStr n)) :
    L.ptsToSchemeHomOver n t a ∈ L.torsionSubset t n := by
  show L.nsmul t n (L.ptsToSchemeHomOver n t a) = L.one t
  apply Subtype.ext
  rw [L.nsmul_coe_eq, L.one_coe_eq_comp_one]
  show (a.1 ≫ L.schemeKerIncl n) ≫ L.schemeNsmul n =
    t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1
  rw [Category.assoc, pullback.condition, ← Category.assoc, a.2]

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsToSchemeHomOver_mem_torsionSubset"
private def _root_.GoodReductionJacobian.RelativeGroupLaw.ptsFwd (a : SchemeHomOver t (L.schemeKerStr n)) : ↥(L.torsionSubset t n) :=
  ⟨L.ptsToSchemeHomOver n t a, L.ptsToSchemeHomOver_mem_torsionSubset n t a⟩

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsFwd"
private def _root_.GoodReductionJacobian.RelativeGroupLaw.kerPointOfTorsion (x : ↥(L.torsionSubset t n)) : SchemeHomOver t (L.schemeKerStr n) := by
  refine ⟨pullback.lift x.1.1 t ?_, ?_⟩
  · rw [← L.nsmul_coe_eq, ← L.one_coe_eq_comp_one]; exact congrArg Subtype.val x.2
  · exact pullback.lift_snd _ _ _

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "kerPointOfTorsion"
theorem kerPointOfTorsion_coe (x : ↥(L.torsionSubset t n)) :
    (L.kerPointOfTorsion n t x).1 = pullback.lift x.1.1 t
      (by rw [← L.nsmul_coe_eq, ← L.one_coe_eq_comp_one]; exact congrArg Subtype.val x.2) := rfl

private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.ptsFwd_kerPointOfTorsion (x : ↥(L.torsionSubset t n)) : L.ptsFwd n t (L.kerPointOfTorsion n t x) = x := by
  apply Subtype.ext; apply Subtype.ext
  show ((L.kerPointOfTorsion n t x).1 ≫ L.schemeKerIncl n) = x.1.1
  rw [kerPointOfTorsion_coe]; exact pullback.lift_fst _ _ _

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsFwd_kerPointOfTorsion"
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.kerPointOfTorsion_ptsFwd (a : SchemeHomOver t (L.schemeKerStr n)) :
    L.kerPointOfTorsion n t (L.ptsFwd n t a) = a := by
  apply Subtype.ext; rw [kerPointOfTorsion_coe]
  apply pullback.hom_ext
  · rw [pullback.lift_fst]; rfl
  · rw [pullback.lift_snd]; exact a.2.symm

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "kerPointOfTorsion_ptsFwd"
private def _root_.GoodReductionJacobian.RelativeGroupLaw.ptsEquiv : SchemeHomOver t (L.schemeKerStr n) ≃ ↥(L.torsionSubset t n) where
  toFun := L.ptsFwd n t
  invFun := L.kerPointOfTorsion n t
  left_inv := L.kerPointOfTorsion_ptsFwd n t
  right_inv := L.ptsFwd_kerPointOfTorsion n t

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsEquiv"
@[scoped simp] theorem ptsEquiv_apply_coe_coe (a : SchemeHomOver t (L.schemeKerStr n)) :
    ((L.ptsEquiv n t a : SchemeHomOver t f) : T ⟶ J) = a.1 ≫ L.schemeKerIncl n := rfl

private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.ptsEquiv_natural {T' : Scheme.{u}} (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (a : SchemeHomOver t (L.schemeKerStr n)) :
    (L.ptsEquiv n t' (schemeHomOverComp ψ hψ a) : SchemeHomOver t' f) =
      schemeHomOverComp ψ hψ (L.ptsEquiv n t a : SchemeHomOver t f) := by
  apply Subtype.ext
  show (ψ ≫ a.1) ≫ L.schemeKerIncl n = ψ ≫ (a.1 ≫ L.schemeKerIncl n)
  rw [Category.assoc]

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsEquiv_natural"
end ptsEquiv

section Lker
variable (L : RelativeGroupLaw R f)
  (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
    L.mul t x y = L.mul t y x)
  (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

include hcomm in
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.nsmul_mul_of_comm (x y : SchemeHomOver t f) (m : ℕ) :
    L.nsmul t m (L.mul t x y) = L.mul t (L.nsmul t m x) (L.nsmul t m y) := by
  induction m with
  | zero => simp [L.one_mul]
  | succ m ih =>
      rw [nsmul_succ, ih, nsmul_succ, nsmul_succ]
      rw [L.mul_assoc, ← L.mul_assoc _ (L.nsmul t m y) x y, hcomm _ (L.nsmul t m y) x,
        L.mul_assoc _ x (L.nsmul t m y) y, ← L.mul_assoc]

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul_mul_of_comm"
include hcomm in
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.isTorsionPoint_mul {x y : SchemeHomOver t f}
    (hx : L.IsTorsionPoint t n x) (hy : L.IsTorsionPoint t n y) :
    L.IsTorsionPoint t n (L.mul t x y) := by
  show L.nsmul t n (L.mul t x y) = L.one t
  rw [L.nsmul_mul_of_comm hcomm t x y n, hx, hy, L.one_mul]

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "isTorsionPoint_mul"
include hcomm in
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.isTorsionPoint_inv {x : SchemeHomOver t f} (hx : L.IsTorsionPoint t n x) :
    L.IsTorsionPoint t n (L.inv t x) := by
  show L.nsmul t n (L.inv t x) = L.one t
  have h : L.mul t (L.nsmul t n x) (L.nsmul t n (L.inv t x)) = L.one t := by
    rw [← L.nsmul_mul_of_comm hcomm, L.mul_inv_cancel, L.nsmul_unit]
  rw [hx, L.one_mul] at h
  exact h

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "isTorsionPoint_inv"
include hcomm in

private def _root_.GoodReductionJacobian.RelativeGroupLaw.kerRelativeGroupLaw : RelativeGroupLaw R (L.schemeKerStr n) where
  mul t x y := (L.ptsEquiv n t).symm
    ⟨L.mul t (L.ptsEquiv n t x).1 (L.ptsEquiv n t y).1,
     L.isTorsionPoint_mul hcomm n t (L.ptsEquiv n t x).2 (L.ptsEquiv n t y).2⟩
  one t := (L.ptsEquiv n t).symm ⟨L.one t, L.isTorsionPoint_unit t n⟩
  inv t x := (L.ptsEquiv n t).symm
    ⟨L.inv t (L.ptsEquiv n t x).1, L.isTorsionPoint_inv hcomm n t (L.ptsEquiv n t x).2⟩
  mul_assoc t x y z := (L.ptsEquiv n t).injective (by
    simp only [Equiv.apply_symm_apply]
    exact Subtype.ext (L.mul_assoc t _ _ _))
  one_mul t x := (L.ptsEquiv n t).injective (by
    simp only [Equiv.apply_symm_apply]
    exact Subtype.ext (L.one_mul t _))
  mul_one t x := (L.ptsEquiv n t).injective (by
    simp only [Equiv.apply_symm_apply]
    exact Subtype.ext (L.mul_one t _))
  inv_mul_cancel t x := (L.ptsEquiv n t).injective (by
    simp only [Equiv.apply_symm_apply]
    exact Subtype.ext (L.inv_mul_cancel t _))
  mul_natural t t' ψ hψ x y := (L.ptsEquiv n t').injective (by
    apply Subtype.ext
    rw [Subtype.val, Equiv.apply_symm_apply]
    show (L.ptsEquiv n t' (schemeHomOverComp ψ hψ ((L.ptsEquiv n t).symm _))).1 =
      L.mul t' (L.ptsEquiv n t' (schemeHomOverComp ψ hψ x)).1
        (L.ptsEquiv n t' (schemeHomOverComp ψ hψ y)).1
    rw [L.ptsEquiv_natural n t t' ψ hψ, Equiv.apply_symm_apply,
      L.ptsEquiv_natural n t t' ψ hψ x, L.ptsEquiv_natural n t t' ψ hψ y]
    exact L.mul_natural t t' ψ hψ _ _)

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "kerRelativeGroupLaw"
include hcomm in
private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.kerRelativeGroupLaw_isCommutative : (L.kerRelativeGroupLaw hcomm n).IsCommutative := fun t x y => by
  show (L.ptsEquiv n t).symm _ = (L.ptsEquiv n t).symm _
  exact congrArg _ (Subtype.ext (hcomm t _ _))

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "kerRelativeGroupLaw_isCommutative"
include hcomm in
@[scoped simp] private theorem _root_.GoodReductionJacobian.RelativeGroupLaw.ptsEquiv_kerRelativeGroupLaw_mul_coe (x y : SchemeHomOver t (L.schemeKerStr n)) :
    ((L.ptsEquiv n t ((L.kerRelativeGroupLaw hcomm n).mul t x y)) : SchemeHomOver t f) =
      L.mul t (L.ptsEquiv n t x).1 (L.ptsEquiv n t y).1 := by
  show ((L.ptsEquiv n t) ((L.ptsEquiv n t).symm _)).1 = _
  rw [Equiv.apply_symm_apply]

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "ptsEquiv_kerRelativeGroupLaw_mul_coe"
end Lker

end GoodReductionJacobian.RelativeGroupLaw
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian.RelativeGroupLaw"

open _root_.GoodReductionJacobian.RelativeGroupLaw _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq.GoodReductionJacobian.RelativeGroupLaw in
set_option maxHeartbeats 6400000 in
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_grpObj_schemeKer_eq
    {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) :
    ∃ (_ : GrpObj (Over.mk (L.schemeKerStr n))) (_ : IsCommMonObj (Over.mk (L.schemeKerStr n))),
      ∃ pts : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
          (Over.mk t ⟶ Over.mk (L.schemeKerStr n)) ≃ L.torsionSubset t n,
        (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
            (a b : Over.mk t ⟶ Over.mk (L.schemeKerStr n)),
          (↑(pts t (a * b)) : SchemeHomOver t f) =
            L.mul t (↑(pts t a)) (↑(pts t b))) ∧
        (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
            (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
            (a : Over.mk t ⟶ Over.mk (L.schemeKerStr n)),
          (↑(pts t' (Over.homMk (U := Over.mk t') (V := Over.mk t) ψ hψ ≫ a)) : SchemeHomOver t' f) =
            GoodReductionJacobian.schemeHomOverComp ψ hψ (↑(pts t a))) := by
  let gK : GrpObj (Over.mk (L.schemeKerStr n)) := (L.kerRelativeGroupLaw hcomm n).grpObjOverMk

  have gKcomm : IsCommMonObj (Over.mk (L.schemeKerStr n)) :=
    (L.kerRelativeGroupLaw hcomm n).isCommMonObj_grpObjOverMk_iff_mul_comm.mpr
      (fun t x y => L.kerRelativeGroupLaw_isCommutative hcomm n t x y)
  refine ⟨gK, gKcomm,
    fun {T} t => (schemeHomOverEquivOverHom t (L.schemeKerStr n)).symm.trans (L.ptsEquiv n t),
    ?_, ?_⟩
  ·
    intro T t a b
    show (L.ptsEquiv n t (overHomToSchemeHomOver (a * b))).1 =
      L.mul t (L.ptsEquiv n t (overHomToSchemeHomOver a)).1
        (L.ptsEquiv n t (overHomToSchemeHomOver b)).1
    rw [(L.kerRelativeGroupLaw hcomm n).overHomToSchemeHomOver_mul t a b]
    exact L.ptsEquiv_kerRelativeGroupLaw_mul_coe hcomm n t _ _
  ·
    intro T T' t t' ψ hψ a
    show (L.ptsEquiv n t' (overHomToSchemeHomOver (Over.homMk (U := Over.mk t') (V := Over.mk t) ψ hψ ≫ a))).1 =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (L.ptsEquiv n t (overHomToSchemeHomOver a)).1
    have hcomp : overHomToSchemeHomOver (Over.homMk (U := Over.mk t') (V := Over.mk t) ψ hψ ≫ a) =
        GoodReductionJacobian.schemeHomOverComp ψ hψ (overHomToSchemeHomOver a) := by
      apply Subtype.ext; simp [overHomToSchemeHomOver, GoodReductionJacobian.schemeHomOverComp]
    rw [hcomp, L.ptsEquiv_natural n t t' ψ hψ]
end S_GoodReductionJacobian_RelativeGroupLaw_exists_grpObj_schemeKer_eq
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_hopfAlgebra_flat_of_grpObj_over_spec

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace GlobalSectionsHopfAlgebra

p2m_open "Opposite CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory MonObj CategoryTheory.MonObj TensorProduct"

universe v₁ v₂ u₁ u₂

section epsilon
p2m_open "Functor CategoryTheory.Functor CategoryTheory.MonoidalCategory.Functor CategoryTheory.Functor.OplaxMonoidal"

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]
  (F : C ⥤ D) [F.OplaxMonoidal]

variable (hF : F.FullyFaithful) (X : C)

omit [F.OplaxMonoidal] in

@[reassoc]
lemma map_braiding_hom_comp_δ [F.OplaxMonoidal] [BraidedCategory C] [BraidedCategory D]
    (X Y : C) :
    F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom := by
  ext <;> simp [← Functor.map_comp]

end epsilon

section delta

variable {R : Type u} [CommRing R] (G : Over (Spec (CommRingCat.of R)))

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (secAlgebra)
attribute [local instance] secAlgebra

lemma isAffine_left [IsFinite G.hom] : IsAffine G.left := isAffine_of_isAffineHom G.hom

attribute [local simp] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.overIsoSpec_hom_left

attribute [local simp] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.overIsoSpec_inv_left

attribute [local simp] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.pointOfAlgHom_left

end delta

section gamma

variable {R : Type u} [CommRing R]

section
variable (G : Over (Spec (CommRingCat.of R)))
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (secAlgebra)
attribute [local instance] secAlgebra

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (algebraMap_sec_def)
lemma secModuleFinite [IsFinite G.hom] : Module.Finite R Γ(G.left, ⊤) := by
  have := isAffine_left G
  rw [← RingHom.finite_algebraMap, algebraMap_sec_def, CommRingCat.hom_comp]
  exact (Scheme.Hom.finite_appTop G.hom).comp
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
end

attribute [local simp] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.convHomMulEquiv'_apply_unop_hom

end gamma

section assembly

variable {R : Type u} [CommRing R] (G : Over (Spec (CommRingCat.of R)))

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (secAlgebra)
attribute [local instance] secAlgebra

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.instOplaxMonoidalOppositeCommAlgCatOverSchemeSpecOfSpecOver

variable [GrpObj G] [IsAffine G.left]

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.grpObjSpec

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.isCommMonObjSpec

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.grpObjΓ

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (isCommMonObj_of_fullyFaithful specOver specOverFullyFaithful ΓOp)
scoped instance isCommMonObjΓ [IsCommMonObj G] : IsCommMonObj (ΓOp G) :=
  isCommMonObj_of_fullyFaithful (specOver R) (specOverFullyFaithful R) (ΓOp G)

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.hopfΓ

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.algΓ

attribute [-instance] CommAlgCat.monObjOpOf

variable (L : Type u) [CommRing L] [Algebra R L]

end assembly

end GlobalSectionsHopfAlgebra
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_hopfAlgebra_flat_of_grpObj_over_spec.GlobalSectionsHopfAlgebra"

namespace FlatUpgrade
open GlobalSectionsHopfAlgebra
variable {R : Type u} [CommRing R] (G : Over (Spec (CommRingCat.of R)))
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (secAlgebra)
attribute [local instance] secAlgebra

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.algΓ
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.FlatUpgrade (secModuleFlat)
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (ΓOp)
theorem flatΓ [GrpObj G] [IsCommMonObj G] [IsFinite G.hom] [Flat G.hom] :
    haveI : IsAffine G.left := isAffine_left G
    Module.Flat R (ΓOp G).unop := by
  have : IsAffine G.left := isAffine_left G
  exact secModuleFlat G

end FlatUpgrade
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_exists_hopfAlgebra_flat_of_grpObj_over_spec.GlobalSectionsHopfAlgebra"

attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.grpObjΓ
attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.hopfAlgebraUnop
attribute [local instance] FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra.isCocommUnop
open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom.GlobalSectionsHopfAlgebra (hopfAlgebraUnop isCocommUnop ptsEquiv ptsEquiv_mul ptsEquiv_natural ΓOp)
attribute [-instance] CommAlgCat.monObjOpOf in
open GlobalSectionsHopfAlgebra FlatUpgrade in
set_option autoImplicit false in
theorem _root_.AlgebraicGeometry.exists_hopfAlgebra_flat_of_grpObj_over_spec (R : Type u) [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] [IsFinite G.hom]
    [Flat G.hom] :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra R A),
      Module.Finite R A ∧ Module.Flat R A ∧ Coalgebra.IsCocomm R A ∧
      ∃ e : ∀ (L : Type u) [CommRing L] [Algebra R L],
          WithConv (A →ₐ[R] L) ≃ (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R L))) ⟶ G),
        (∀ (L : Type u) [CommRing L] [Algebra R L], ∀ (φ ψ : WithConv (A →ₐ[R] L)),
            e L (φ * ψ) = e L φ * e L ψ) ∧
        (∀ (L L' : Type u) [CommRing L] [Algebra R L] [CommRing L'] [Algebra R L'],
          ∀ (g : L →ₐ[R] L') (φ : WithConv (A →ₐ[R] L)),
            (e L' (.toConv (g.comp φ.ofConv))).left =
              Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e L φ).left) := by
  have : IsAffine G.left := isAffine_left G
  exact ⟨(ΓOp G).unop, inferInstance, hopfAlgebraUnop (ΓOp G), secModuleFinite G,
    flatΓ G, isCocommUnop (ΓOp G), fun L _ _ => ptsEquiv G L,
    fun L _ _ φ ψ => ptsEquiv_mul G L φ ψ,
    fun L L' _ _ _ _ g φ => ptsEquiv_natural G L L' g φ⟩
end S_AlgebraicGeometry_exists_hopfAlgebra_flat_of_grpObj_over_spec
end FermatProofs
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_torsion_of_isFinite_of_flat_schemeNsmul
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u

set_option maxHeartbeats 6400000 in
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_torsion_of_isFinite_of_flat_schemeNsmul
    {R : Type u} [CommRing R]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hfin : IsFinite (L.schemeNsmul n)) (hflat : Flat (L.schemeNsmul n)) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra R H),
      Module.Finite R H ∧ Module.Flat R H ∧ Coalgebra.IsCocomm R H ∧
      ∃ e : ∀ (T : Type u) [CommRing T] [Algebra R T],
          WithConv (H →ₐ[R] T) ≃
            L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n,
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (H →ₐ[R] T)),
          ((e T (φ * ψ)).val : SchemeHomOver _ f) =
            L.mul _ (e T φ).val (e T ψ).val) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
            (g : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
          ((e T' (.toConv (g.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).val.1) := by
  obtain ⟨gK, gKcomm, pts, hmul, hnat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_grpObj_schemeKer_eq L hcomm n
  let := gK; let := gKcomm
  have := hfin; have := hflat
  have : IsFinite (Over.mk (L.schemeKerStr n)).hom := by
    show IsFinite (L.schemeKerStr n); infer_instance
  have : Flat (Over.mk (L.schemeKerStr n)).hom := by
    show Flat (L.schemeKerStr n); infer_instance
  obtain ⟨H, iCR, iHA, hFinH, hCohomologyFlatBaseChange, hCocomm, e', he'mul, he'nat⟩ :=
    AlgebraicGeometry.exists_hopfAlgebra_flat_of_grpObj_over_spec R (Over.mk (L.schemeKerStr n))
  refine ⟨H, iCR, iHA, hFinH, hCohomologyFlatBaseChange, hCocomm,
    fun T _ _ => (e' T).trans (pts (Spec.map (CommRingCat.ofHom (algebraMap R T)))), ?_, ?_⟩
  · intro T _ _ φ ψ
    show ((pts _) ((e' T) (φ * ψ))).val = L.mul _ ((pts _) ((e' T) φ)).val ((pts _) ((e' T) ψ)).val
    rw [he'mul T φ ψ]
    exact hmul _ (e' T φ) (e' T ψ)
  · intro T T' _ _ _ _ g φ
    show ((pts _) ((e' T') (.toConv (g.comp φ.ofConv)))).val.1 =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ((pts _) ((e' T) φ)).val.1
    have hψ : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R T)) =
        Spec.map (CommRingCat.ofHom (algebraMap R T')) := by
      rw [← Spec.map_comp]; congr 1; ext r; exact g.commutes r
    have hLeft := he'nat T T' g φ
    have hOverEq : (e' T') (.toConv (g.comp φ.ofConv)) =
        (Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) hψ :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R T'))) ⟶
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R T)))) ≫ (e' T) φ := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left]
      exact hLeft
    rw [hOverEq]
    have := hnat (Spec.map (CommRingCat.ofHom (algebraMap R T)))
      (Spec.map (CommRingCat.ofHom (algebraMap R T')))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) hψ ((e' T) φ)
    rw [this]
    rfl
end S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_torsion_of_isFinite_of_flat_schemeNsmul
end FermatProofs
end
