import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TheoremOfTheCube
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Tensor
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_sliceAt_mumfordBundle_mul_tensor_of_commRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped CategoryTheory.MonObj

noncomputable section

namespace SliceAdd

variable {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

abbrev Y : Over (Spec (CommRingCat.of S)) := Over.mk (pullback.snd f t ≫ t)

abbrev Fpt : Y (f := f) t ⟶ Over.mk f := schemeHomOverToOverHom (L.fstPoint t)
abbrev Spt (x : SchemeHomOver t f) : Y (f := f) t ⟶ Over.mk f := schemeHomOverToOverHom (L.sndPoint t x)

theorem sndPoint_mul (x y : SchemeHomOver t f) :
    L.sndPoint t (L.mul t x y) = L.mul (pullback.snd f t ≫ t) (L.sndPoint t x) (L.sndPoint t y) := by
  have e1 : ∀ z : SchemeHomOver t f, schemeHomOverComp (pullback.snd f t) rfl z = L.sndPoint t z :=
    fun z => Subtype.ext rfl
  have h := L.mul_natural t (pullback.snd f t ≫ t) (pullback.snd f t) rfl x y
  rw [e1, e1, e1] at h
  exact h

theorem left_Fpt_mul_Spt (x : SchemeHomOver t f) :
    letI := L.grpObjOverMk
    (Fpt L t * Spt L t x).left = L.mulRight t x := by
  let := L.grpObjOverMk
  have h := L.overHomToSchemeHomOver_mul (pullback.snd f t ≫ t) (Fpt L t) (Spt L t x)
  rw [Fpt, Spt, overHomToSchemeHomOver_schemeHomOverToOverHom, overHomToSchemeHomOver_schemeHomOverToOverHom] at h
  exact congrArg Subtype.val h

theorem Spt_mul_Spt (x y : SchemeHomOver t f) :
    letI := L.grpObjOverMk
    Spt L t x * Spt L t y = Spt L t (L.mul t x y) := by
  let := L.grpObjOverMk
  apply overHomToSchemeHomOver_injective
  rw [L.overHomToSchemeHomOver_mul, Spt, Spt, Spt, overHomToSchemeHomOver_schemeHomOverToOverHom,
    overHomToSchemeHomOver_schemeHomOverToOverHom, overHomToSchemeHomOver_schemeHomOverToOverHom, sndPoint_mul]

abbrev SliceCorrectionFactor (𝓛 : A.Modules) : (pullback f t).Modules :=
  (Scheme.Modules.pullback (Y (f := f) t).hom).obj ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛)

theorem cube (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x y : SchemeHomOver t f) :
    letI := L.grpObjOverMk
    Nonempty (
      (Scheme.Modules.pullback (Fpt L t * Spt L t x * Spt L t y).left).obj 𝓛 ⊗
        (Scheme.Modules.pullback (Fpt L t).left).obj 𝓛 ⊗
          (Scheme.Modules.pullback (Spt L t x).left).obj 𝓛 ⊗ (Scheme.Modules.pullback (Spt L t y).left).obj 𝓛 ≅
      (Scheme.Modules.pullback (Fpt L t * Spt L t x).left).obj 𝓛 ⊗
        (Scheme.Modules.pullback (Fpt L t * Spt L t y).left).obj 𝓛 ⊗
          (Scheme.Modules.pullback (Spt L t x * Spt L t y).left).obj 𝓛 ⊗ SliceCorrectionFactor L t 𝓛) := by
  let := L.grpObjOverMk
  exact AlgebraicGeometry.Polarisation.nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing f L hc hA 𝓛 h𝓛
    (Fpt L t) (Spt L t x) (Spt L t y)

theorem locIsoOnBase_sliceCorrectionFactor (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    LocIsoOnBase (pullback.snd f t) (SliceCorrectionFactor L t 𝓛) (𝟙_ _) := by
  intro s
  have hN : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback t).obj
      ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛)) := (h𝓛.pullback _).pullback _
  obtain ⟨U, hs, ⟨τ⟩⟩ := hN.1 s
  refine ⟨U, hs, ⟨?_⟩⟩
  refine (Scheme.Modules.pullbackComp _ _).app _ ≪≫ (Scheme.Modules.pullbackCongr (?_ : (pullback.snd f t ⁻¹ᵁ U).ι ≫ (Y (f := f) t).hom =
      ((pullback.snd f t) ∣_ U ≫ U.ι) ≫ t)).app _ ≪≫
    ((Scheme.Modules.pullbackComp ((pullback.snd f t) ∣_ U ≫ U.ι) t).app _).symm ≪≫
    ((Scheme.Modules.pullbackComp ((pullback.snd f t) ∣_ U) U.ι).app _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso τ ≪≫ Scheme.Modules.pullbackUnitIso _ ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso _).symm
  rw [morphismRestrict_ι, Category.assoc]
  rfl

section CubeTensorRearrangement

universe v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

def swapMid (a b c d : C) : (a ⊗ b) ⊗ (c ⊗ d) ≅ (a ⊗ c) ⊗ (b ⊗ d) :=
  α_ a b (c ⊗ d) ≪≫ whiskerLeftIso a ((α_ b c d).symm ≪≫ whiskerRightIso (β_ b c) d ≪≫ α_ c b d) ≪≫
    (α_ a c (b ⊗ d)).symm

def cubeRearrangeIso {Pfg Pfh Pgh P3 U V W DU DV DW Dgh : C}
    (cube : P3 ⊗ (U ⊗ (V ⊗ W)) ≅ Pfg ⊗ (Pfh ⊗ Pgh))
    (eU : U ⊗ DU ≅ 𝟙_ C) (eV : V ⊗ DV ≅ 𝟙_ C) (eW : W ⊗ DW ≅ 𝟙_ C) (eGH : Pgh ⊗ Dgh ≅ 𝟙_ C) :
    (Pfg ⊗ (DU ⊗ DV)) ⊗ (Pfh ⊗ (DU ⊗ DW)) ≅ P3 ⊗ (DU ⊗ Dgh) :=
  let M : C := U ⊗ (V ⊗ W)
  let N : C := DU ⊗ (DV ⊗ DW)

  let stepB : Pfg ⊗ Pfh ≅ (P3 ⊗ Dgh) ⊗ M :=
    (ρ_ (Pfg ⊗ Pfh)).symm ≪≫ whiskerLeftIso (Pfg ⊗ Pfh) eGH.symm ≪≫ (α_ (Pfg ⊗ Pfh) Pgh Dgh).symm ≪≫
      whiskerRightIso (α_ Pfg Pfh Pgh ≪≫ cube.symm) Dgh ≪≫
      α_ P3 M Dgh ≪≫ whiskerLeftIso P3 (β_ M Dgh) ≪≫ (α_ P3 Dgh M).symm

  let stepD : (DU ⊗ DV) ⊗ (DU ⊗ DW) ≅ DU ⊗ N := swapMid DU DV DU DW ≪≫ α_ DU DU (DV ⊗ DW)

  let MN : M ⊗ N ≅ 𝟙_ C :=
    swapMid U (V ⊗ W) DU (DV ⊗ DW) ≪≫ (eU ⊗ᵢ (swapMid V W DV DW ≪≫ (eV ⊗ᵢ eW) ≪≫ λ_ (𝟙_ C))) ≪≫ λ_ (𝟙_ C)
  swapMid Pfg (DU ⊗ DV) Pfh (DU ⊗ DW) ≪≫ (stepB ⊗ᵢ stepD) ≪≫ swapMid (P3 ⊗ Dgh) M DU N ≪≫
    whiskerLeftIso ((P3 ⊗ Dgh) ⊗ DU) MN ≪≫ ρ_ ((P3 ⊗ Dgh) ⊗ DU) ≪≫ α_ P3 Dgh DU ≪≫ whiskerLeftIso P3 (β_ Dgh DU)

end CubeTensorRearrangement

theorem sliceAt_addMor (z : SchemeHomOver t f) :
    letI := L.grpObjOverMk
    sliceAt f z ≫ addMor f L = (Fpt L t * Spt L t z).left := by
  let := L.grpObjOverMk
  rw [left_Fpt_mul_Spt]
  have hψ : sliceAt f z ≫ (pullback.fst f f ≫ f) = pullback.snd f t ≫ t := by
    rw [← Category.assoc, sliceAt, pullback.lift_fst]; exact pullback.condition
  have nat := L.mul_natural (pullback.fst f f ≫ f) (pullback.snd f t ≫ t) (sliceAt f z) hψ
    ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
  have hP : schemeHomOverComp (sliceAt f z) hψ ⟨pullback.fst f f, rfl⟩ = L.fstPoint t :=
    Subtype.ext (by rw [schemeHomOverComp_coe, RelativeGroupLaw.fstPoint_coe]; unfold sliceAt; exact pullback.lift_fst _ _ _)
  have hQ : schemeHomOverComp (sliceAt f z) hψ ⟨pullback.snd f f, pullback.condition.symm⟩ = L.sndPoint t z :=
    Subtype.ext (by rw [schemeHomOverComp_coe, RelativeGroupLaw.sndPoint_coe]; unfold sliceAt; exact pullback.lift_snd _ _ _)
  rw [hP, hQ] at nat
  have h1 := congrArg Subtype.val nat
  simpa [schemeHomOverComp, addMor, RelativeGroupLaw.mulRight] using h1

theorem sliceAt_fst (z : SchemeHomOver t f) : sliceAt f z ≫ pullback.fst f f = (Fpt L t).left := by
  unfold sliceAt; exact pullback.lift_fst _ _ _

theorem sliceAt_snd (z : SchemeHomOver t f) : sliceAt f z ≫ pullback.snd f f = (Spt L t z).left := by
  unfold sliceAt; exact pullback.lift_snd _ _ _

def cmp (z : SchemeHomOver t f) (g : pullback f f ⟶ A) (g' : pullback f t ⟶ A) (hg : sliceAt f z ≫ g = g')
    (M : A.Modules) :
    (Scheme.Modules.pullback (sliceAt f z)).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback g').obj M :=
  (Scheme.Modules.pullbackComp (sliceAt f z) g).app M ≪≫ (Scheme.Modules.pullbackCongr hg).app M

def sliceIso (𝓛 : A.Modules) (z : SchemeHomOver t f) :
    letI := L.grpObjOverMk
    (Scheme.Modules.pullback (sliceAt f z)).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (Fpt L t * Spt L t z).left).obj 𝓛 ⊗
        ((Scheme.Modules.pullback (Fpt L t).left).obj (Scheme.Modules.dual 𝓛) ⊗
          (Scheme.Modules.pullback (Spt L t z).left).obj (Scheme.Modules.dual 𝓛)) := by
  letI := L.grpObjOverMk
  unfold mumfordBundle
  exact Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    (cmp t z _ _ (sliceAt_addMor L t z) 𝓛 ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
      (cmp t z _ _ (sliceAt_fst L t z) _ ⊗ᵢ cmp t z _ _ (sliceAt_snd L t z) _)))

def cancelIso {X : Scheme.{0}} (φ : X ⟶ A) (𝓛 : A.Modules) (e𝓛 : 𝓛 ⊗ Scheme.Modules.dual 𝓛 ≅ 𝟙_ A.Modules) :
    (Scheme.Modules.pullback φ).obj 𝓛 ⊗ (Scheme.Modules.pullback φ).obj (Scheme.Modules.dual 𝓛) ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pullbackTensorObjIso φ _ _).symm ≪≫ (Scheme.Modules.pullback φ).mapIso e𝓛 ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso φ

def pairCancel {P Q DP DQ : (pullback f t).Modules} (eP : P ⊗ DP ≅ 𝟙_ _) (eQ : Q ⊗ DQ ≅ 𝟙_ _) :
    (P ⊗ Q) ⊗ (DP ⊗ DQ) ≅ 𝟙_ _ :=
  swapMid P Q DP DQ ≪≫ (eP ⊗ᵢ eQ) ≪≫ λ_ _

theorem main (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (x y : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗
        (Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (sliceAt f (L.mul t x y))).obj (mumfordBundle f L 𝓛) ⊗
        (Scheme.Modules.pullback (Y (f := f) t).hom).obj
          (Scheme.Modules.dual ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛))) := by
  let := L.grpObjOverMk
  obtain ⟨e𝓛⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).2
  have he : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛) := h𝓛.pullback _
  obtain ⟨eE⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 he).2
  obtain ⟨c⟩ := cube L t hc hA 𝓛 h𝓛 x y
  have hFS : (Fpt L t * Spt L t x * Spt L t y).left = (Fpt L t * Spt L t (L.mul t x y)).left := by
    rw [mul_assoc, Spt_mul_Spt]
  have hS : (Spt L t x * Spt L t y).left = (Spt L t (L.mul t x y)).left := by
    rw [Spt_mul_Spt]
  have T := cubeRearrangeIso c (cancelIso (Fpt L t).left 𝓛 e𝓛) (cancelIso (Spt L t x).left 𝓛 e𝓛)
    (cancelIso (Spt L t y).left 𝓛 e𝓛)
    (pairCancel t (cancelIso (Spt L t x * Spt L t y).left 𝓛 e𝓛) (cancelIso (Y (f := f) t).hom _ eE))
  let B := ((Scheme.Modules.pullbackCongr hFS).app 𝓛 ⊗ᵢ
      (Iso.refl ((Scheme.Modules.pullback (Fpt L t).left).obj (Scheme.Modules.dual 𝓛)) ⊗ᵢ
        (Scheme.Modules.pullbackCongr hS).app (Scheme.Modules.dual 𝓛))) ≪≫ (sliceIso L t 𝓛 (L.mul t x y)).symm
  exact ⟨(sliceIso L t 𝓛 x ⊗ᵢ sliceIso L t 𝓛 y) ≪≫ T ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    (B ⊗ᵢ Iso.refl _)⟩

end SliceAdd

end

theorem solution
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t f) :
    LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f (L.mul t x y))).obj (mumfordBundle f L 𝓛)) ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛)) := by
  obtain ⟨e⟩ := SliceAdd.main L t hc hA 𝓛 h𝓛 x y
  have Q := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  have ofIso : ∀ {M M' : (pullback f t).Modules}, (M ≅ M') → LocIsoOnBase (pullback.snd f t) M M' :=
    fun e _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

  have hE := SliceAdd.locIsoOnBase_sliceCorrectionFactor L t (Scheme.Modules.dual 𝓛) (Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).1
  have hD : LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (SliceAdd.Y (f := f) t).hom).obj
        (Scheme.Modules.dual ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛))) (𝟙_ _) := by
    obtain ⟨d⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 (L.one (𝟙 (Spec (CommRingCat.of S)))).1 h𝓛
    exact Q.trans (ofIso ((Scheme.Modules.pullback _).mapIso d.symm)) hE
  exact Q.symm (Q.trans (ofIso e) (Q.trans (LocIsoOnBase.tensor (Q.refl _) hD) (ofIso (ρ_ _))))
end S_AlgebraicGeometry_Polarisation_locIsoOnBase_sliceAt_mumfordBundle_mul_tensor_of_commRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.locIsoOnBase_sliceAt_mumfordBundle_mul_tensor_of_commRing
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t f) :
    LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f (L.mul t x y))).obj (mumfordBundle f L 𝓛)) ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_sliceAt_mumfordBundle_mul_tensor_of_commRing.solution
end
