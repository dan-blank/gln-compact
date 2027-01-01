import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafDescent.FullyFaithful
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IsoOfLocallyIsoRigidified
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LineBundles.AutomorphismLiftAlongSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FiniteTrivializingCover
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackRigidified
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackUnique
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoEquivalence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackIdentity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoLocalizationCoverDescent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedAdditive
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoOverProductRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.DrinfeldKernelFiniteEtaleOpenImmersion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.CocycleDescentData
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_map_eq_of_isPullback_of_faithfullyFlat


universe u v v' u' w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace InvertibleHomFlatDescent

section abstract

p2m_open "CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat"

variable {C : Type w} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'})
  {S X P : C} (p : X ⟶ S) (q₁ q₂ : P ⟶ X) (hP : IsPullback q₁ q₂ p p)

@[reassoc]
theorem catIso_hom_inv_app {A B : Cat.{v', u'}} {G H : A ⟶ B} (e : G ≅ H) (Z : A) :
    e.hom.toNatTrans.app Z ≫ e.inv.toNatTrans.app Z = 𝟙 _ := by
  rw [← Cat.Hom₂.comp_app, e.hom_inv_id]; rfl

theorem catIso_hom_inv_app_left {A B : Cat.{v', u'}} {G H : A ⟶ B} (e : G ≅ H) (Z : A) {W W' : B}
    (f : G.toFunctor.obj Z ⟶ W) (g : W ⟶ W') :
    e.hom.toNatTrans.app Z ≫ (e.inv.toNatTrans.app Z ≫ f) ≫ g = f ≫ g := by
  rw [← Category.assoc, ← Category.assoc, catIso_hom_inv_app, Category.id_comp]

theorem catIso_hom_inv_app_right {A B : Cat.{v', u'}} {G H : A ⟶ B} (e : G ≅ H) (Z : A) {W : B}
    (f : W ⟶ G.toFunctor.obj Z) :
    (f ≫ e.hom.toNatTrans.app Z) ≫ e.inv.toNatTrans.app Z = f := by
  rw [Category.assoc, catIso_hom_inv_app, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
theorem comm_of_kernelPair {L M : F.obj (.mk (Opposite.op S))}
    (α : (F.map p.op.toLoc).toFunctor.obj L ⟶ (F.map p.op.toLoc).toFunctor.obj M)
    (H0 : (F.map q₁.op.toLoc).toFunctor.map α ≫
        (DescentData.ofObj (F := F) (f := fun _ : Unit => p) M).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hP.w rfl =
      (DescentData.ofObj (F := F) (f := fun _ : Unit => p) L).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hP.w rfl ≫
        (F.map q₂.op.toLoc).toFunctor.map α)
    ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : Unit⦄ (f₁ f₂ : Y ⟶ X) (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q) :
    (F.map f₁.op.toLoc).toFunctor.map ((fun _ : Unit => α) i₁) ≫
        ((F.toDescentData (fun _ : Unit => p)).obj M).hom q (i₁ := i₁) (i₂ := i₂) f₁ f₂ hf₁ hf₂ =
      ((F.toDescentData (fun _ : Unit => p)).obj L).hom q (i₁ := i₁) (i₂ := i₂) f₁ f₂ hf₁ hf₂ ≫
        (F.map f₂.op.toLoc).toFunctor.map ((fun _ : Unit => α) i₂) := by
  obtain ⟨⟩ := i₁; obtain ⟨⟩ := i₂
  dsimp only [Pseudofunctor.toDescentData_obj]
  let l : Y ⟶ P := hP.lift f₁ f₂ (hf₁.trans hf₂.symm)
  have hl₁ : l ≫ q₁ = f₁ := hP.lift_fst _ _ _
  have hl₂ : l ≫ q₂ = f₂ := hP.lift_snd _ _ _
  have hq : l ≫ (q₂ ≫ p) = q := by rw [← Category.assoc, hl₂, hf₂]

  have E : ∀ (N : F.obj (.mk (Opposite.op S))),
      (DescentData.ofObj (F := F) (f := fun _ : Unit => p) N).hom q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ =
        (F.mapComp' q₁.op.toLoc l.op.toLoc f₁.op.toLoc (by rw [← hl₁]; rfl)).hom.toNatTrans.app _ ≫
          (F.map l.op.toLoc).toFunctor.map
            ((DescentData.ofObj (F := F) (f := fun _ : Unit => p) N).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hP.w rfl) ≫
          (F.mapComp' q₂.op.toLoc l.op.toLoc f₂.op.toLoc (by rw [← hl₂]; rfl)).inv.toNatTrans.app _ := by
    intro N
    rw [map_eq_pullHom _ l f₁ f₂ hl₁ hl₂,
      (DescentData.ofObj (F := F) (f := fun _ : Unit => p) N).pullHom_hom l (q₂ ≫ p) q hq q₁ q₂ hP.w rfl f₁ f₂ hl₁ hl₂]
    erw [catIso_hom_inv_app_left, catIso_hom_inv_app_right]
  erw [E M, E L]
  simp only [DescentData.ofObj_obj, Category.assoc]
  rw [← Category.assoc, F.mapComp'_hom_naturality q₁.op.toLoc l.op.toLoc f₁.op.toLoc _ α]

  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (CategoryStruct.comp
    ((F.mapComp' q₁.op.toLoc l.op.toLoc f₁.op.toLoc (by rw [← hl₁]; rfl)).hom.toNatTrans.app
      ((F.map p.op.toLoc).toFunctor.obj L))) ?_
  have h1 : (F.map l.op.toLoc).toFunctor.map ((F.map q₁.op.toLoc).toFunctor.map α) ≫
      (F.map l.op.toLoc).toFunctor.map
        ((DescentData.ofObj (F := F) (f := fun _ : Unit => p) M).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hP.w rfl) =
      (F.map l.op.toLoc).toFunctor.map
        ((DescentData.ofObj (F := F) (f := fun _ : Unit => p) L).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hP.w rfl) ≫
      (F.map l.op.toLoc).toFunctor.map ((F.map q₂.op.toLoc).toFunctor.map α) := by
    rw [← Functor.map_comp, H0]
    exact Functor.map_comp _ _ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg _ (F.mapComp'_inv_naturality q₂.op.toLoc l.op.toLoc f₂.op.toLoc _ α)

end abstract

section scheme

noncomputable abbrev FF := (Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

theorem eqToHom_sandwich {D : Type (u + 1)} [Category.{u} D] {a b c d e : D} (A : a ⟶ b) (h₁ : b = c) (h₂ : c = d)
    (B : d ⟶ e) : (A ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ B = A ≫ eqToHom (h₁.trans h₂) ≫ B := by
  simp

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_descentData_obj_eq_of_cocycle_of_isPullback.LDescDatumAux (cat_eqToHom_app)
theorem ofObj_hom_eq {T T' Y : Scheme.{u}} (p : T' ⟶ T) (X : T.Modules)
    (q : Y ⟶ T) (f₁ f₂ : Y ⟶ T') (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q) :
    (Pseudofunctor.DescentData.ofObj (F := FF) (f := fun _ : Unit => p) X).hom q (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ =
      (Scheme.Modules.pullbackComp f₁ p).hom.app X ≫ (Scheme.Modules.pullbackCongr (hf₁.trans hf₂.symm)).hom.app X ≫
        (Scheme.Modules.pullbackComp f₂ p).inv.app X := by
  subst hf₂
  dsimp only [Pseudofunctor.DescentData.ofObj, Pseudofunctor.mapComp']
  simp only [Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    eqToIso.hom, eqToIso.inv, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app]
  rw [cat_eqToHom_app, cat_eqToHom_app]
  have e1 : (FF.mapComp p.op.toLoc f₁.op.toLoc).inv.toNatTrans.app X = (Scheme.Modules.pullbackComp f₁ p).hom.app X := rfl
  have e2 : (FF.mapComp p.op.toLoc f₂.op.toLoc).hom.toNatTrans.app X = (Scheme.Modules.pullbackComp f₂ p).inv.app X := rfl
  rw [e1, e2]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
  exact eqToHom_sandwich _ _ _ _

theorem toDescentData_map_hom_eq {T T' : Scheme.{u}} (p : T' ⟶ T) {L M : T.Modules} (β : L ⟶ M) :
    ((FF.toDescentData (fun _ : Unit => p)).map β).hom () = (Scheme.Modules.pullback p).map β := rfl

theorem H0_of_hα {T T' T'' : Scheme.{u}} (p : T' ⟶ T) (q₁ q₂ : T'' ⟶ T') (hq : q₁ ≫ p = q₂ ≫ p)
    (L M : T.Modules) (α : (Scheme.Modules.pullback p).obj L ⟶ (Scheme.Modules.pullback p).obj M)
    (hα : (Scheme.Modules.pullback q₁).map α ≫ ((Scheme.Modules.pullbackComp q₁ p).app M).hom ≫
        ((Scheme.Modules.pullbackCongr hq).app M).hom ≫ ((Scheme.Modules.pullbackComp q₂ p).app M).inv =
      ((Scheme.Modules.pullbackComp q₁ p).app L).hom ≫ ((Scheme.Modules.pullbackCongr hq).app L).hom ≫
        ((Scheme.Modules.pullbackComp q₂ p).app L).inv ≫ (Scheme.Modules.pullback q₂).map α) :
    (FF.map q₁.op.toLoc).toFunctor.map α ≫
      (Pseudofunctor.DescentData.ofObj (F := FF) (f := fun _ : Unit => p) M).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hq rfl =
      (Pseudofunctor.DescentData.ofObj (F := FF) (f := fun _ : Unit => p) L).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hq rfl ≫
        (FF.map q₂.op.toLoc).toFunctor.map α := by
  rw [ofObj_hom_eq, ofObj_hom_eq]
  have h := hα
  simp only [Iso.app_hom, Iso.app_inv] at h
  exact h

theorem descend_hom {T T' T'' : Scheme.{u}} (p : T' ⟶ T) [IsAffineHom p] [Flat p] [Surjective p]
    (q₁ q₂ : T'' ⟶ T') (hPB : IsPullback q₁ q₂ p p)
    (L M : T.Modules) (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (α : (Scheme.Modules.pullback p).obj L ⟶ (Scheme.Modules.pullback p).obj M)
    (H0 : (FF.map q₁.op.toLoc).toFunctor.map α ≫
      (Pseudofunctor.DescentData.ofObj (F := FF) (f := fun _ : Unit => p) M).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hPB.w rfl =
      (Pseudofunctor.DescentData.ofObj (F := FF) (f := fun _ : Unit => p) L).hom (q₂ ≫ p) (i₁ := ()) (i₂ := ()) q₁ q₂ hPB.w rfl ≫
        (FF.map q₂.op.toLoc).toFunctor.map α) :
    ∃! β : L ⟶ M, (Scheme.Modules.pullback p).map β = α := by
  let Φ : (FF.toDescentData (fun _ : Unit => p)).obj L ⟶ (FF.toDescentData (fun _ : Unit => p)).obj M :=
    { hom := fun _ => α
      comm := comm_of_kernelPair FF p q₁ q₂ hPB α H0 }
  have bij := AlgebraicGeometry.Scheme.Modules.IsInvertible.toDescentData_map_bijective_of_isAffineHom_of_flat_of_surjective
    p L M hL hM
  obtain ⟨β, hβ⟩ := bij.2 Φ
  have hΦ : Pseudofunctor.DescentData.Hom.hom Φ () = α := rfl
  refine ⟨β, ?_, fun β' hβ' => bij.1 ?_⟩
  · show (Scheme.Modules.pullback p).map β = α
    rw [← toDescentData_map_hom_eq, hβ, hΦ]
  · show (FF.toDescentData fun _ : Unit => p).map β' = (FF.toDescentData fun _ : Unit => p).map β
    rw [hβ]
    ext i
    obtain ⟨⟩ := i
    rw [toDescentData_map_hom_eq, hΦ]
    exact hβ'

open FermatProofs.S_AlgebraicGeometry_existsUnique_comp_eq_of_isPullback_of_faithfullyFlat.FaithfullyFlatMorphismDescent (flat_specMap)
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_map_eq_of_isPullback_of_faithfullyFlat
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {T T' T'' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S'))
    (p : T' ⟶ T) (hp : IsPullback p t' t (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (t'' : T'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (q₁ q₂ : T'' ⟶ T')
    (hq₁ : IsPullback q₁ t'' t' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S'))))
    (hq₂ : IsPullback q₂ t'' t' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (hq : q₁ ≫ p = q₂ ≫ p)
    (L M : T.Modules) (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (α : (Scheme.Modules.pullback p).obj L ⟶ (Scheme.Modules.pullback p).obj M)
    (hα : (Scheme.Modules.pullback q₁).map α ≫ ((Scheme.Modules.pullbackComp q₁ p).app M).hom ≫
        ((Scheme.Modules.pullbackCongr hq).app M).hom ≫ ((Scheme.Modules.pullbackComp q₂ p).app M).inv =
      ((Scheme.Modules.pullbackComp q₁ p).app L).hom ≫ ((Scheme.Modules.pullbackCongr hq).app L).hom ≫
        ((Scheme.Modules.pullbackComp q₂ p).app L).inv ≫ (Scheme.Modules.pullback q₂).map α) :
    ∃! β : L ⟶ M, (Scheme.Modules.pullback p).map β = α := by
  let ι := Spec.map (CommRingCat.ofHom (algebraMap S S'))
  let ιL := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S'))
  let ιR := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)
  have : Flat ι := flat_specMap
  have : Surjective ι := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have : IsAffineHom ι := inferInstance
  have : Flat p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : Surjective p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : IsAffineHom p := MorphismProperty.of_isPullback hp.flip inferInstance
  have hSpec : IsPullback ιL ιR ι ι :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S S' S')
  have norms_le_uniformBound : IsPullback (t'' ≫ ιR) q₁ ι (t' ≫ ι) := hq₁.flip.paste_horiz hSpec.flip
  have hbig' : IsPullback (q₂ ≫ t') q₁ ι (p ≫ t) := by rw [hq₂.w, hp.w]; exact norms_le_uniformBound
  have hPB : IsPullback q₁ q₂ p p := (IsPullback.of_right hbig' hq.symm hp.flip).flip
  exact descend_hom p q₁ q₂ hPB L M hL hM α (H0_of_hα p q₁ q₂ hq L M α hα)

end scheme

end InvertibleHomFlatDescent

end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_existsUnique_map_eq_of_isPullback_of_faithfullyFlat
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_map_cocycle_of_pullback_section_map_eq


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace NormalizedIsoCocycle

p2m_open "AlgebraicGeometry.Scheme.Modules"

section sec

variable {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S']
  {T T' T'' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S'))
  (p : T' ⟶ T) (hp : IsPullback p t' t (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
  (t'' : T'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (q₁ q₂ : T'' ⟶ T')
  (hq₁ : IsPullback q₁ t'' t' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S'))))
  (hq₂ : IsPullback q₂ t'' t' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
  (hq : q₁ ≫ p = q₂ ≫ p)
  (e : Spec (CommRingCat.of S) ⟶ T) (e' : Spec (CommRingCat.of S') ⟶ T') (he' : e' ≫ t' = 𝟙 _)
  (hpe : e' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ e)

noncomputable def eSec : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ T'' :=
  hq₁.lift (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫ e') (𝟙 _)
    (by rw [Category.assoc, he', Category.comp_id, Category.id_comp])

omit hp hq₂ hq hpe in
theorem eSec_q₁ : eSec t' t'' q₁ hq₁ e' he' ≫ q₁ =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫ e' :=
  hq₁.lift_fst _ _ _

omit hp hq₂ hq hpe in
theorem eSec_t'' : eSec t' t'' q₁ hq₁ e' he' ≫ t'' = 𝟙 _ := hq₁.lift_snd _ _ _

include hp hq₂ hq hpe in
theorem eSec_q₂ : eSec t' t'' q₁ hq₁ e' he' ≫ q₂ =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e' := by
  have hσ : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S')) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S S')) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S S')) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S S' S')).w
  apply hp.hom_ext
  · rw [Category.assoc, ← hq, ← Category.assoc, eSec_q₁, Category.assoc, hpe, Category.assoc, hpe,
      ← Category.assoc, ← Category.assoc, hσ]
  · rw [Category.assoc, hq₂.w, ← Category.assoc, eSec_t'', Category.id_comp, Category.assoc, he', Category.comp_id]

end sec


noncomputable def normIso {B A Y₂ T₂ : Scheme.{u}} (e : B ⟶ A) (ι₂ : Y₂ ⟶ A) (ε₂ : T₂ ⟶ Y₂) (p₂ : T₂ ⟶ B)
    (hp₂ : ε₂ ≫ ι₂ = p₂ ≫ e) (X : A.Modules) (hXe : (Scheme.Modules.pullback e).obj X ≅ SheafOfModules.unit B.ringCatSheaf) :
    (Scheme.Modules.pullback ε₂).obj ((Scheme.Modules.pullback ι₂).obj X) ≅ SheafOfModules.unit T₂.ringCatSheaf :=
  (pullbackComp ε₂ ι₂).app X ≪≫ (pullbackCongr hp₂).app X ≪≫ ((pullbackComp p₂ e).app X).symm ≪≫
    (Scheme.Modules.pullback p₂).mapIso hXe ≪≫ Scheme.Modules.pullbackUnitIso p₂

theorem normIso_congr {B A Y₂ T₂ : Scheme.{u}} (e : B ⟶ A) (ι₂ : Y₂ ⟶ A) (ε₂ : T₂ ⟶ Y₂) {p₂ p₂' : T₂ ⟶ B}
    (h : p₂ = p₂') (hp₂ : ε₂ ≫ ι₂ = p₂ ≫ e) (hp₂' : ε₂ ≫ ι₂ = p₂' ≫ e) (X : A.Modules)
    (hXe : (Scheme.Modules.pullback e).obj X ≅ SheafOfModules.unit B.ringCatSheaf) :
    normIso e ι₂ ε₂ p₂ hp₂ X hXe = normIso e ι₂ ε₂ p₂' hp₂' X hXe := by
  subst h; rfl


theorem _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback_map_cocycle_of_pullback_section_map_eq
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra S S']
    {T T' T'' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S'))
    (p : T' ⟶ T) (hp : IsPullback p t' t (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (t'' : T'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (q₁ q₂ : T'' ⟶ T')
    (hq₁ : IsPullback q₁ t'' t' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S'))))
    (hq₂ : IsPullback q₂ t'' t' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (hq : q₁ ≫ p = q₂ ≫ p)
    (hΓ'' : Function.Surjective (t''.appTop).hom)
    (e : Spec (CommRingCat.of S) ⟶ T) (he : e ≫ t = 𝟙 _)
    (e' : Spec (CommRingCat.of S') ⟶ T') (he' : e' ≫ t' = 𝟙 _)
    (hpe : e' ≫ p = Spec.map (CommRingCat.ofHom (algebraMap S S')) ≫ e)
    (L M : T.Modules) (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (τL : (Scheme.Modules.pullback e).obj L ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (τM : (Scheme.Modules.pullback e).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
    (α : (Scheme.Modules.pullback p).obj L ≅ (Scheme.Modules.pullback p).obj M)
    (hα : (Scheme.Modules.pullback e').map α.hom =
      ((Scheme.Modules.pullbackComp e' p).app L ≪≫ (Scheme.Modules.pullbackCongr hpe).app L ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap S S'))) e).app L).symm ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap S S')))).mapIso (τL ≪≫ τM.symm) ≪≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap S S'))) e).app M ≪≫
        ((Scheme.Modules.pullbackCongr hpe).app M).symm ≪≫ ((Scheme.Modules.pullbackComp e' p).app M).symm).hom) :
    (Scheme.Modules.pullback q₁).map α.hom ≫ ((Scheme.Modules.pullbackComp q₁ p).app M).hom ≫
        ((Scheme.Modules.pullbackCongr hq).app M).hom ≫ ((Scheme.Modules.pullbackComp q₂ p).app M).inv =
      ((Scheme.Modules.pullbackComp q₁ p).app L).hom ≫ ((Scheme.Modules.pullbackCongr hq).app L).hom ≫
        ((Scheme.Modules.pullbackComp q₂ p).app L).inv ≫ (Scheme.Modules.pullback q₂).map α.hom := by

  let σ := Spec.map (CommRingCat.ofHom (algebraMap S S'))
  let σL := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S'))
  let σR := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)
  have hσ : σL ≫ σ = σR ≫ σ :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S S' S')).w

  let e'' := eSec t' t'' q₁ hq₁ e' he'
  have he₁ : e'' ≫ q₁ = σL ≫ e' := eSec_q₁ t' t'' q₁ hq₁ e' he'
  have he₂ : e'' ≫ q₂ = σR ≫ e' := eSec_q₂ t t' p hp t'' q₁ q₂ hq₁ hq₂ hq e e' he' hpe
  have het : e'' ≫ t'' = 𝟙 _ := eSec_t'' t' t'' q₁ hq₁ e' he'
  have hp₂L : e'' ≫ (q₁ ≫ p) = (σL ≫ σ) ≫ e := by
    rw [← Category.assoc, he₁, Category.assoc, hpe, Category.assoc]
  have hp₂R : e'' ≫ (q₁ ≫ p) = (σR ≫ σ) ≫ e := by
    rw [hq, ← Category.assoc, he₂, Category.assoc, hpe, Category.assoc]

  have hφ : (Scheme.Modules.pullback e').map α.hom =
      ((pullbackComp e' p).app L ≪≫ (pullbackCongr hpe).app L ≪≫ ((pullbackComp σ e).app L).symm ≪≫
          (Scheme.Modules.pullback σ).mapIso τL ≪≫ Scheme.Modules.pullbackUnitIso σ).hom ≫
        ((pullbackComp e' p).app M ≪≫ (pullbackCongr hpe).app M ≪≫ ((pullbackComp σ e).app M).symm ≪≫
          (Scheme.Modules.pullback σ).mapIso τM ≪≫ Scheme.Modules.pullbackUnitIso σ).inv := by
    rw [hα, ← Iso.symm_hom, ← Iso.trans_hom]
    congr 1
    simp only [Functor.comp_obj, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
      Iso.self_symm_id_assoc]
    rfl

  have R1 := AlgebraicGeometry.Scheme.Modules.pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization
    e p (q₁ ≫ p) e' σ hpe e'' (σL ≫ σ) hp₂L q₁ rfl σL he₁ rfl L M τL τM α hφ
  have R2 := AlgebraicGeometry.Scheme.Modules.pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization
    e p (q₁ ≫ p) e' σ hpe e'' (σR ≫ σ) hp₂R q₂ hq.symm σR he₂ rfl L M τL τM α hφ

  have hN : ∀ (X : T.Modules) (hXe : (Scheme.Modules.pullback e).obj X ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf),
      ((pullbackComp e'' (q₁ ≫ p)).app X ≪≫ (pullbackCongr hp₂L).app X ≪≫ ((pullbackComp (σL ≫ σ) e).app X).symm ≪≫
        (Scheme.Modules.pullback (σL ≫ σ)).mapIso hXe ≪≫ Scheme.Modules.pullbackUnitIso (σL ≫ σ)) =
      ((pullbackComp e'' (q₁ ≫ p)).app X ≪≫ (pullbackCongr hp₂R).app X ≪≫ ((pullbackComp (σR ≫ σ) e).app X).symm ≪≫
        (Scheme.Modules.pullback (σR ≫ σ)).mapIso hXe ≪≫ Scheme.Modules.pullbackUnitIso (σR ≫ σ)) :=
    fun X hXe => normIso_congr e (q₁ ≫ p) e'' hσ hp₂L hp₂R X hXe

  let γ₁ : (Scheme.Modules.pullback (q₁ ≫ p)).obj L ≅ (Scheme.Modules.pullback (q₁ ≫ p)).obj M :=
    ((pullbackComp q₁ p).app L ≪≫ (pullbackCongr (rfl : q₁ ≫ p = q₁ ≫ p)).app L).symm ≪≫
      (Scheme.Modules.pullback q₁).mapIso α ≪≫ ((pullbackComp q₁ p).app M ≪≫ (pullbackCongr (rfl : q₁ ≫ p = q₁ ≫ p)).app M)
  let γ₂ : (Scheme.Modules.pullback (q₁ ≫ p)).obj L ≅ (Scheme.Modules.pullback (q₁ ≫ p)).obj M :=
    ((pullbackComp q₂ p).app L ≪≫ (pullbackCongr hq.symm).app L).symm ≪≫
      (Scheme.Modules.pullback q₂).mapIso α ≪≫ ((pullbackComp q₂ p).app M ≪≫ (pullbackCongr hq.symm).app M)
  have hγ : γ₁ = γ₂ := by
    apply AlgebraicGeometry.Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop
      t'' e'' het hΓ'' _ _ (hL.pullback (q₁ ≫ p))
    show (Scheme.Modules.pullback e'').map γ₁.hom = (Scheme.Modules.pullback e'').map γ₂.hom
    rw [R1, R2, hN L τL, hN M τM]

  have hq₁α : (Scheme.Modules.pullback q₁).mapIso α =
      ((pullbackComp q₁ p).app L ≪≫ (pullbackCongr (rfl : q₁ ≫ p = q₁ ≫ p)).app L) ≪≫ γ₂ ≪≫
        ((pullbackComp q₁ p).app M ≪≫ (pullbackCongr (rfl : q₁ ≫ p = q₁ ≫ p)).app M).symm := by
    rw [← hγ]; simp [γ₁]
  have cL : ∀ (X : T.Modules) {a b : T'' ⟶ T} (h : a = b),
      (pullbackCongr h).app X = eqToIso (by rw [h]) := by
    intro X a b h; subst h; rfl
  have es : ∀ {X Y : T''.Modules} (h : X = Y), (eqToIso h).symm = eqToIso h.symm := by
    intro X Y h; cases h; rfl
  have et : ∀ {X Y Z W : T''.Modules} (h₁ : X = Y) (h₂ : Y = Z) (γ : Z ≅ W),
      eqToIso h₁ ≪≫ eqToIso h₂ ≪≫ γ = eqToIso (h₁.trans h₂) ≪≫ γ := by
    intro X Y Z W h₁ h₂ γ; cases h₁; cases h₂; simp
  have er : ∀ {X W : T''.Modules} (h : X = X) (γ : X ≅ W), eqToIso h ≪≫ γ = γ := by
    intro X W h γ; simp
  have key : (Scheme.Modules.pullback q₁).mapIso α ≪≫
      ((pullbackComp q₁ p).app M ≪≫ (pullbackCongr hq).app M ≪≫ ((pullbackComp q₂ p).app M).symm) =
      ((pullbackComp q₁ p).app L ≪≫ (pullbackCongr hq).app L ≪≫ ((pullbackComp q₂ p).app L).symm) ≪≫
        (Scheme.Modules.pullback q₂).mapIso α := by
    rw [hq₁α]
    simp only [Functor.comp_obj, γ₂, cL, eqToIso_refl, Iso.trans_refl, Iso.refl_trans, Iso.trans_symm,
      Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id,
      es, et]
  have := congrArg Iso.hom key
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at this
  exact this

end NormalizedIsoCocycle

end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_pullback_map_cocycle_of_pullback_section_map_eq
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_nonempty_iso_of_pullback_locally_iso_of_faithfullyFlat_of_rigidified


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

noncomputable section

namespace RigidifiedBundleIsoDescent

def PC {X Y Z : Scheme.{0}} (k : X ⟶ Y) (l : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback l).obj M) ≅ (Scheme.Modules.pullback (k ≫ l)).obj M :=
  (Scheme.Modules.pullbackComp k l).app M

theorem includeLeftRingHom_comp_algebraMap {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] :
    (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S').comp (algebraMap S S') =
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom.comp (algebraMap S S') := by
  ext r
  exact ((Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').commutes r).trans
    ((Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').commutes r).symm

end RigidifiedBundleIsoDescent

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.BirigidifiedAdditivity (pullbackObjCongr)
open RigidifiedBundleIsoDescent in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.nonempty_iso_of_pullback_locally_iso_of_faithfullyFlat_of_rigidified
    {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u : PolarisedAbelianScheme g d n S) (v : PolarisedAbelianScheme g d n S') (c : v.A ⟶ u.A)
    (hc : CategoryTheory.IsPullback c v.f u.f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L M : u.A.Modules) (hL : Scheme.Modules.IsInvertible L) (hM : Scheme.Modules.IsInvertible M)
    (hLe : Nonempty ((Scheme.Modules.pullback (u.L.one (𝟙 _)).1).obj L ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf))
    (hMe : Nonempty ((Scheme.Modules.pullback (u.L.one (𝟙 _)).1).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf))
    (hloc : ∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (v.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback c).obj L) ≅
        (Scheme.Modules.pullback (v.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback c).obj M))) :
    Nonempty (L ≅ M) := by
  classical
  obtain ⟨tL⟩ := hLe
  obtain ⟨tM⟩ := hMe
  set e := (u.L.one (𝟙 _)).1 with he_def
  have he : e ≫ u.f = 𝟙 _ := (u.L.one (𝟙 _)).2
  set σ := Spec.map (CommRingCat.ofHom (algebraMap S S')) with hσ

  have w₀ : (σ ≫ e) ≫ u.f = 𝟙 _ ≫ σ := by rw [Category.assoc, he, Category.comp_id, Category.id_comp]
  let e' : Spec (CommRingCat.of S') ⟶ v.A := hc.lift (σ ≫ e) (𝟙 _) w₀
  have he'c : e' ≫ c = σ ≫ e := hc.lift_fst _ _ _
  have he'f : e' ≫ v.f = 𝟙 _ := hc.lift_snd _ _ _

  let γ : ∀ N : u.A.Modules, (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj N) ≅
      (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback e).obj N) :=
    fun N => PC e' c N ≪≫ pullbackObjCongr he'c N ≪≫ (PC σ e N).symm
  let tL' : (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj L) ≅
      SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf :=
    γ L ≪≫ (Scheme.Modules.pullback σ).mapIso tL ≪≫ Scheme.Modules.pullbackUnitIso σ
  let tM' : (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj M) ≅
      SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf :=
    γ M ≪≫ (Scheme.Modules.pullback σ).mapIso tM ≪≫ Scheme.Modules.pullbackUnitIso σ

  have hΓ := GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away v.bundle
  obtain ⟨α₀⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_of_locally_of_pullback_section_trivial
    v.f e' he'f hΓ.2 _ _ (hL.pullback c) (hM.pullback c) ⟨tL'⟩ ⟨tM'⟩ hloc

  let NCiso : ∀ (L M : u.A.Modules)
      (τL : (Scheme.Modules.pullback e).obj L ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)
      (τM : (Scheme.Modules.pullback e).obj M ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf),
      (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj L) ≅
        (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj M) := fun L M τL τM =>
    (Scheme.Modules.pullbackComp e' c).app L ≪≫ (Scheme.Modules.pullbackCongr he'c).app L ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap S S'))) e).app L).symm ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap S S')))).mapIso (τL ≪≫ τM.symm) ≪≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap S S'))) e).app M ≪≫
        ((Scheme.Modules.pullbackCongr he'c).app M).symm ≪≫ ((Scheme.Modules.pullbackComp e' c).app M).symm
  let β' := NCiso L M tL tM
  let μ : (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj L) ≅
      (Scheme.Modules.pullback e').obj ((Scheme.Modules.pullback c).obj L) :=
    (Scheme.Modules.pullback e').mapIso α₀ ≪≫ β'.symm
  obtain ⟨θ, hθ⟩ := AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_map_hom_eq_of_pullback_section_trivial
    v.f e' he'f ((Scheme.Modules.pullback c).obj L) ⟨tL'⟩ μ
  let α : (Scheme.Modules.pullback c).obj L ≅ (Scheme.Modules.pullback c).obj M := θ.symm ≪≫ α₀
  have hθ' : (Scheme.Modules.pullback e').mapIso θ = μ := Iso.ext hθ
  have hnorm : (Scheme.Modules.pullback e').map α.hom = β'.hom := by
    show (Scheme.Modules.pullback e').map (θ.inv ≫ α₀.hom) = β'.hom
    rw [Functor.map_comp, ← Functor.mapIso_inv, hθ']
    simp [μ]
  have hnormI : (Scheme.Modules.pullback e').mapIso α = β' := Iso.ext hnorm
  have hnorm' : (Scheme.Modules.pullback e').map α.symm.hom = (NCiso M L tM tL).hom := by
    show (Scheme.Modules.pullback e').map α.inv = (NCiso M L tM tL).hom
    rw [← Functor.mapIso_inv, hnormI]
    simp only [β', NCiso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_inv,
      Functor.mapIso_hom, Category.assoc]

  set i₁ := (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S') with hi₁
  set i₂ := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom with hi₂
  have hS : Spec.map (CommRingCat.ofHom i₁) ≫ σ = Spec.map (CommRingCat.ofHom i₂) ≫ σ := by
    rw [hσ, ← FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp, ← FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp, hi₁, hi₂, includeLeftRingHom_comp_algebraMap]
  obtain ⟨w, hw⟩ := PolarisedAbelianScheme.exists_isPullback i₁ v
  obtain ⟨q₁, hq₁, -, -, -⟩ := hw
  have wq : (q₁ ≫ c) ≫ u.f = (w.f ≫ Spec.map (CommRingCat.ofHom i₂)) ≫ σ := by
    rw [Category.assoc, hc.w, ← Category.assoc, hq₁.w, Category.assoc, Category.assoc, hS]
  let q₂ := hc.lift (q₁ ≫ c) (w.f ≫ Spec.map (CommRingCat.ofHom i₂)) wq
  have hq : q₁ ≫ c = q₂ ≫ c := (hc.lift_fst _ _ _).symm
  have hq₂f : q₂ ≫ v.f = w.f ≫ Spec.map (CommRingCat.ofHom i₂) := hc.lift_snd _ _ _
  have hq₂ : CategoryTheory.IsPullback q₂ w.f v.f (Spec.map (CommRingCat.ofHom i₂)) := by
    refine IsPullback.of_right ?_ hq₂f hc
    rw [← hq, ← hS]
    exact hq₁.paste_horiz hc
  have hΓ'' := (GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away w.bundle).1

  have hcoc := AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback_map_cocycle_of_pullback_section_map_eq
    u.f v.f c hc w.f q₁ q₂ hq₁ hq₂ hq hΓ'' e he e' he'f he'c L M hL hM tL tM α hnorm
  have hcoc' := AlgebraicGeometry.Scheme.Modules.IsInvertible.pullback_map_cocycle_of_pullback_section_map_eq
    u.f v.f c hc w.f q₁ q₂ hq₁ hq₂ hq hΓ'' e he e' he'f he'c M L hM hL tM tL α.symm hnorm'

  obtain ⟨β, hβ, -⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_map_eq_of_isPullback_of_faithfullyFlat
    u.f v.f c hc w.f q₁ q₂ hq₁ hq₂ hq L M hL hM α.hom hcoc
  obtain ⟨β₂, hβ₂, -⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_map_eq_of_isPullback_of_faithfullyFlat
    u.f v.f c hc w.f q₁ q₂ hq₁ hq₂ hq M L hM hL α.symm.hom hcoc'
  have hid : ∀ (N : u.A.Modules) (hN : Scheme.Modules.IsInvertible N) (x : N ⟶ N),
      (Scheme.Modules.pullback c).map x = 𝟙 _ → x = 𝟙 _ := by
    intro N hN x hx
    have hc1 : (Scheme.Modules.pullback q₁).map (𝟙 ((Scheme.Modules.pullback c).obj N)) ≫
        ((Scheme.Modules.pullbackComp q₁ c).app N).hom ≫ ((Scheme.Modules.pullbackCongr hq).app N).hom ≫
          ((Scheme.Modules.pullbackComp q₂ c).app N).inv =
        ((Scheme.Modules.pullbackComp q₁ c).app N).hom ≫ ((Scheme.Modules.pullbackCongr hq).app N).hom ≫
          ((Scheme.Modules.pullbackComp q₂ c).app N).inv ≫ (Scheme.Modules.pullback q₂).map (𝟙 _) := by
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
      erw [Category.comp_id]
    obtain ⟨β₀, -, hu⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.existsUnique_map_eq_of_isPullback_of_faithfullyFlat
      u.f v.f c hc w.f q₁ q₂ hq₁ hq₂ hq N N hN hN (𝟙 _) hc1
    exact (hu x hx).trans (hu (𝟙 _) (CategoryTheory.Functor.map_id _ _)).symm
  have h12 : β ≫ β₂ = 𝟙 _ := hid L hL _ (by rw [Functor.map_comp, hβ, hβ₂]; exact α.hom_inv_id)
  have h21 : β₂ ≫ β = 𝟙 _ := hid M hM _ (by rw [Functor.map_comp, hβ₂, hβ]; exact α.inv_hom_id)
  exact ⟨⟨β, β₂, h12, h21⟩⟩

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_nonempty_iso_of_pullback_locally_iso_of_faithfullyFlat_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le_of_rigidified


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian"
open scoped TensorProduct

universe u

noncomputable section

namespace RigidifiedPolarisedComparison

section Cmp

variable {g d n : ℕ}

structure Cmp {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S') (gA : u'.A ⟶ u.A) : Prop where
  sq : CategoryTheory.IsPullback gA u'.f u.f (Spec.map (CommRingCat.ofHom φ))
  mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ gA =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ gA, by rw [Category.assoc, sq.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ gA, by rw [Category.assoc, sq.w, ← Category.assoc, y.2]⟩).1
  lev : ∀ i, (u'.P i).1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1

theorem Cmp.of_isPullback {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'}
    (h : PolarisedAbelianScheme.IsPullback φ u u') :
    ∃ gA : u'.A ⟶ u.A, Cmp φ u u' gA ∧ Nonempty ((Scheme.Modules.pullback gA).obj u.pol ≅ u'.pol) := by
  obtain ⟨gA, hg, hmul, hP, polarization_condition⟩ := h
  exact ⟨gA, ⟨hg, hmul, hP⟩, polarization_condition⟩

theorem Cmp.congr {S S' : Type} [CommRing S] [CommRing S'] {φ φ' : S →+* S'}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {gA : u'.A ⟶ u.A}
    (h : Cmp φ u u' gA) (e : φ = φ') : Cmp φ' u u' gA := by
  subst e; exact h

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.PolarisedDescentProductIso (mul_val_congr')
theorem Cmp.comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'} {ψ : S' →+* S''}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {u'' : PolarisedAbelianScheme g d n S''}
    {a : u'.A ⟶ u.A} {b : u''.A ⟶ u'.A} (ha : Cmp φ u u' a) (hb : Cmp ψ u' u'' b) :
    Cmp (ψ.comp φ) u u'' (b ≫ a) := by
  have hsq : CategoryTheory.IsPullback (b ≫ a) u''.f u.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp]; exact hb.sq.paste_horiz ha.sq
  refine ⟨hsq, ?_, ?_⟩
  · intro T t x y
    rw [← Category.assoc, hb.mul, ha.mul]
    exact mul_val_congr' u.L (by rw [FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp, Category.assoc]) _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  · intro i
    rw [← Category.assoc, hb.lev, Category.assoc, ha.lev, ← Category.assoc, FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp]

theorem Cmp.of_iso {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
    {u : PolarisedAbelianScheme g d n S} {u' w : PolarisedAbelianScheme g d n S'}
    {a : u'.A ⟶ u.A} (ha : Cmp φ u u' a) (e : w.A ≅ u'.A) (he : e.hom ≫ u'.f = w.f)
    (hemul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t w.f),
      (w.L.mul t x y).1 ≫ e.hom =
        (u'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (heP : ∀ i, (w.P i).1 ≫ e.hom = (u'.P i).1) :
    Cmp φ u w (e.hom ≫ a) := by
  have h1 : CategoryTheory.IsPullback e.hom w.f u'.f (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have hsq : CategoryTheory.IsPullback (e.hom ≫ a) w.f u.f (Spec.map (CommRingCat.ofHom φ)) := by
    have := h1.paste_horiz ha.sq
    rwa [Category.id_comp] at this
  refine ⟨hsq, ?_, ?_⟩
  · intro T t x y
    rw [← Category.assoc, hemul, ha.mul]
    exact mul_val_congr' u.L rfl _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  · intro i
    rw [← Category.assoc, heP, ha.lev]

theorem Cmp.lift {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'} {ψ : S' →+* S''} {χ : S →+* S''}
    (hχ : χ = ψ.comp φ)
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {w : PolarisedAbelianScheme g d n S''}
    {a : u'.A ⟶ u.A} (ha : Cmp φ u u' a) {m : w.A ⟶ u.A} (hm : Cmp χ u w m) :
    ∃ b : w.A ⟶ u'.A, b ≫ a = m ∧ Cmp ψ u' w b := by
  subst hχ
  have hw : m ≫ u.f = (w.f ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [hm.sq.w, FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp, Category.assoc]
  let b : w.A ⟶ u'.A := ha.sq.lift m (w.f ≫ Spec.map (CommRingCat.ofHom ψ)) hw
  have hb₁ : b ≫ a = m := ha.sq.lift_fst _ _ _
  have hb₂ : b ≫ u'.f = w.f ≫ Spec.map (CommRingCat.ofHom ψ) := ha.sq.lift_snd _ _ _
  have hsq : CategoryTheory.IsPullback b w.f u'.f (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ hb₂ ha.sq
    rw [hb₁, ← FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp]
    exact hm.sq
  refine ⟨b, hb₁, hsq, ?_, ?_⟩
  · intro T t x y
    apply ha.sq.hom_ext
    · rw [Category.assoc, hb₁, hm.mul, ha.mul]
      exact mul_val_congr' u.L (by rw [FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp, Category.assoc]) _ _ _ _
        (show x.1 ≫ m = (x.1 ≫ b) ≫ a by rw [Category.assoc, hb₁])
        (show y.1 ≫ m = (y.1 ≫ b) ≫ a by rw [Category.assoc, hb₁])
    · simp only [Category.assoc, hb₂, reassoc_of% (w.L.mul t x y).2]
      exact ((u'.L.mul _ _ _).2).symm
  · intro i
    apply ha.sq.hom_ext
    · rw [Category.assoc, hb₁, hm.lev, Category.assoc, ha.lev, ← Category.assoc, FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.specMap_comp]
    · rw [Category.assoc, hb₂, ← Category.assoc, (w.P i).2, Category.assoc, (u'.P i).2, Category.id_comp,
        Category.comp_id]

end Cmp

section LocIso

def LocIso {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (M N : X.Modules) : Prop :=
  ∀ s : ↥(Spec (CommRingCat.of R)), ∃ U : (Spec (CommRingCat.of R)).Opens, s ∈ U ∧
    Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj N)

variable {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}

theorem LocIso.of_iso {M N : X.Modules} (e : M ≅ N) : LocIso f M N :=
  fun s => ⟨⊤, TopologicalSpace.Opens.mem_top s, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

theorem LocIso.rfl (M : X.Modules) : LocIso f M M := LocIso.of_iso (Iso.refl M)

theorem LocIso.symm {M N : X.Modules} (h : LocIso f M N) : LocIso f N M := fun s => by
  obtain ⟨U, hs, ⟨e⟩⟩ := h s
  exact ⟨U, hs, ⟨e.symm⟩⟩

theorem LocIso.trans {M N P : X.Modules} (h₁ : LocIso f M N) (h₂ : LocIso f N P) : LocIso f M P :=
  _root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.LocIso.trans h₁ h₂

theorem LocIso.pullback {R' : Type} [CommRing R'] {Y : Scheme.{0}} {f' : Y ⟶ Spec (CommRingCat.of R')}
    (ψ : R →+* R') (k : Y ⟶ X) (hk : k ≫ f = f' ≫ Spec.map (CommRingCat.ofHom ψ))
    {M N : X.Modules} (h : LocIso f M N) :
    LocIso f' ((Scheme.Modules.pullback k).obj M) ((Scheme.Modules.pullback k).obj N) := fun s' => by
  obtain ⟨U, hsU, ⟨e⟩⟩ := h ((Spec.map (CommRingCat.ofHom ψ)).base s')
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U, hsU, ?_⟩
  have hle : f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U) ≤ k ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← hk, Scheme.Hom.comp_preimage]
  let r := k.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U)) hle
  have hr : (f' ⁻¹ᵁ (Spec.map (CommRingCat.ofHom ψ) ⁻¹ᵁ U)).ι ≫ k = r ≫ (f ⁻¹ᵁ U).ι :=
    (Scheme.Hom.resLE_comp_ι k hle).symm
  exact ⟨(Scheme.Modules.pullbackComp _ k).app M ≪≫ (Scheme.Modules.pullbackCongr hr).app M ≪≫
    ((Scheme.Modules.pullbackComp r _).app M).symm ≪≫ (Scheme.Modules.pullback r).mapIso e ≪≫
    (Scheme.Modules.pullbackComp r _).app N ≪≫ (Scheme.Modules.pullbackCongr hr.symm).app N ≪≫
    ((Scheme.Modules.pullbackComp _ k).app N).symm⟩

end LocIso

end RigidifiedPolarisedComparison

end

noncomputable section

namespace RigidifiedPolarisedComparison

section Cartesian

variable {R R' : Type} [CommRing R] [CommRing R'] {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
  {f' : A' ⟶ Spec (CommRingCat.of R')} (L : RelativeGroupLaw R f) (L' : RelativeGroupLaw R' f')
  (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) (g : A' ⟶ A) (hg : IsPullback g f' f ι)
  (hmul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ g =
      (L.mul (t' ≫ ι) ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)

def pushAlong {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) (P : SchemeHomOver t' f') :
    SchemeHomOver (t' ≫ ι) f :=
  ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩

include hmul in
theorem one_g {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    (L'.one t').1 ≫ g = (L.one (t' ≫ ι)).1 := by
  let := L.pointGroup (t' ≫ ι)
  let x : SchemeHomOver (t' ≫ ι) f := pushAlong ι g hg t' (L'.one t')
  have h := hmul t' (L'.one t') (L'.one t')
  rw [L'.one_mul] at h
  have hx : x = x * x := Subtype.ext h
  have : x = 1 := by
    have h2 : x * x = x * 1 := by rw [mul_one]; exact hx.symm
    exact mul_left_cancel h2
  exact congrArg Subtype.val this

open FermatProofs.CerednikDrinfeldKernelFiniteEtale.LevEtaleCritBody (coe_one)
include hmul in
theorem unit_g : (L'.one (𝟙 _)).1 ≫ g = ι ≫ (L.one (𝟙 _)).1 := by
  rw [one_g L L' ι g hg hmul, coe_one, Category.id_comp]

end Cartesian

section Descent

variable {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.BirigidifiedAdditivity (pbComp)
theorem descend (hn : 3 ≤ n) (hn' : IsUnit ((n : ℕ) : S))
    (u u' : PolarisedAbelianScheme g d n S) (v : PolarisedAbelianScheme g d n S') (c : v.A ⟶ u.A)
    (hc : Cmp (algebraMap S S') u v c) (κ : (Scheme.Modules.pullback c).obj u.pol ≅ v.pol)
    (ψ : v.A ⟶ u'.A) (hψ : Cmp (algebraMap S S') u' v ψ)
    (hψpol : LocIso v.f ((Scheme.Modules.pullback ψ).obj u'.pol) v.pol) :
    (∃ E : u.A ⟶ u'.A, c ≫ E = ψ) ∧ (∀ {Y : Scheme.{0}} (a b : u.A ⟶ Y), c ≫ a = c ≫ b → a = b) := by
  classical
  set alg := algebraMap S S' with halg
  set i₁ := (Algebra.TensorProduct.includeLeftRingHom : S' →+* S' ⊗[S] S') with hi₁
  set i₂ := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom with hi₂
  have E12 : i₁.comp alg = i₂.comp alg := by rw [hi₁, hi₂, halg]; exact FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison.includeLeftRingHom_comp_algebraMap
  have hn'' : IsUnit ((n : ℕ) : S' ⊗[S] S') := by
    simpa only [map_natCast] using hn'.map (algebraMap S (S' ⊗[S] S'))

  obtain ⟨w, hw⟩ := PolarisedAbelianScheme.exists_isPullback i₁ v
  obtain ⟨p, hp, ⟨κp⟩⟩ := Cmp.of_isPullback hw
  obtain ⟨q, hqc, hq⟩ := Cmp.lift (ψ := i₂) (χ := i₂.comp alg) rfl hc ((hc.comp hp).congr E12)

  have huniq : ∀ {Y : Scheme.{0}} (a b : u.A ⟶ Y), c ≫ a = c ≫ b → a = b := by
    intro Y a b hab
    have hcoc : p ≫ (c ≫ a) = q ≫ (c ≫ a) := by rw [← Category.assoc, ← Category.assoc, hqc]
    obtain ⟨φ, -, hu⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat u.f v.f c hc.sq w.f p q
      hp.sq hq.sq hqc.symm (c ≫ a) hcoc
    exact (hu a rfl).trans (hu b hab.symm).symm
  refine ⟨?_, huniq⟩

  have hg₁ : Cmp (i₁.comp alg) u' w (p ≫ ψ) := hψ.comp hp
  have hg₂ : Cmp (i₁.comp alg) u' w (q ≫ ψ) := (hψ.comp hq).congr E12.symm
  have hpol₁ : LocIso w.f ((Scheme.Modules.pullback (p ≫ ψ)).obj u'.pol) w.pol :=
    (LocIso.of_iso (pbComp p ψ u'.pol)).trans
      ((LocIso.pullback _ p hp.sq.w hψpol).trans (LocIso.of_iso κp))
  have G : (Scheme.Modules.pullback q).obj v.pol ≅ w.pol :=
    (Scheme.Modules.pullback q).mapIso κ.symm ≪≫ (pbComp q c u.pol).symm ≪≫
      (Scheme.Modules.pullbackCongr hqc).app u.pol ≪≫ pbComp p c u.pol ≪≫
      (Scheme.Modules.pullback p).mapIso κ ≪≫ κp
  have hpol₂ : LocIso w.f ((Scheme.Modules.pullback (q ≫ ψ)).obj u'.pol) w.pol :=
    (LocIso.of_iso (pbComp q ψ u'.pol)).trans
      ((LocIso.pullback _ q hq.sq.w hψpol).trans (LocIso.of_iso G))
  have hcyc : p ≫ ψ = q ≫ ψ :=
    AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally hn (i₁.comp alg) hn''
      u' w _ _ hg₁.sq hg₁.mul hg₁.lev hpol₁ hg₂.sq hg₂.mul hg₂.lev hpol₂
  obtain ⟨E, hE, -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat u.f v.f c hc.sq w.f p q
    hp.sq hq.sq hqc.symm ψ hcyc
  exact ⟨E, hE⟩

end Descent

end RigidifiedPolarisedComparison

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.BirigidifiedAdditivity (pbComp)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_iso_of_isPullback_evalRingHom.PolarisedDescentProductIso (mul_val_congr')
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison (baseChange_epi specMap_epi)
open RigidifiedPolarisedComparison in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le_of_rigidified
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u₁ u₂ : PolarisedAbelianScheme g d n S)

    (hrig₁ : Nonempty ((Scheme.Modules.pullback (u₁.L.one (𝟙 _)).1).obj u₁.pol ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf))
    (hrig₂ : Nonempty ((Scheme.Modules.pullback (u₂.L.one (𝟙 _)).1).obj u₂.pol ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf))
    (v₁ v₂ : PolarisedAbelianScheme g d n S')
    (h₁ : PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁)
    (h₂ : PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂)
    (h : PolarisedAbelianScheme.Iso v₁ v₂) :
    PolarisedAbelianScheme.Iso u₁ u₂ := by
  classical
  obtain ⟨c₁, hc₁, ⟨κ₁⟩⟩ := Cmp.of_isPullback h₁
  obtain ⟨c₂, hc₂, ⟨κ₂⟩⟩ := Cmp.of_isPullback h₂
  obtain ⟨e, he, hemul, heP, hepol⟩ := h

  have he' : e.inv ≫ v₁.f = v₂.f := by rw [← he, Iso.inv_hom_id_assoc]
  have hemul' : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t v₂.f),
      (v₂.L.mul t x y).1 ≫ e.inv =
        (v₁.L.mul t ⟨x.1 ≫ e.inv, by rw [Category.assoc, he']; exact x.2⟩
          ⟨y.1 ≫ e.inv, by rw [Category.assoc, he']; exact y.2⟩).1 := by
    intro T t x y
    have h0 := hemul t ⟨x.1 ≫ e.inv, by rw [Category.assoc, he']; exact x.2⟩
      ⟨y.1 ≫ e.inv, by rw [Category.assoc, he']; exact y.2⟩
    have h2 := congrArg (· ≫ e.inv) h0
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
    rw [h2]
    congr 1
    exact mul_val_congr' v₂.L rfl _ _ _ _
      (show x.1 = (x.1 ≫ e.inv) ≫ e.hom by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (show y.1 = (y.1 ≫ e.inv) ≫ e.hom by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  have heP' : ∀ i, (v₂.P i).1 ≫ e.inv = (v₁.P i).1 := fun i => by
    rw [← heP i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hepol' : LocIso v₂.f ((Scheme.Modules.pullback e.inv).obj v₁.pol) v₂.pol := by
    have hk : e.inv ≫ v₁.f = v₂.f ≫ Spec.map (CommRingCat.ofHom (RingHom.id S')) := by
      rw [he', CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    have L0 := LocIso.pullback _ e.inv hk hepol
    exact L0.symm.trans (LocIso.of_iso ((pbComp e.inv e.hom v₂.pol).symm ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id).app v₂.pol ≪≫ (Scheme.Modules.pullbackId _).app v₂.pol))

  have hψ₁ : Cmp (algebraMap S S') u₂ v₁ (e.hom ≫ c₂) := hc₂.of_iso e he hemul heP
  have hψ₂ : Cmp (algebraMap S S') u₁ v₂ (e.inv ≫ c₁) := hc₁.of_iso e.symm he' hemul' heP'
  have hψpol₁ : LocIso v₁.f ((Scheme.Modules.pullback (e.hom ≫ c₂)).obj u₂.pol) v₁.pol :=
    (LocIso.of_iso (pbComp e.hom c₂ u₂.pol ≪≫ (Scheme.Modules.pullback e.hom).mapIso κ₂)).trans hepol
  have hψpol₂ : LocIso v₂.f ((Scheme.Modules.pullback (e.inv ≫ c₁)).obj u₁.pol) v₂.pol :=
    (LocIso.of_iso (pbComp e.inv c₁ u₁.pol ≪≫ (Scheme.Modules.pullback e.inv).mapIso κ₁)).trans hepol'
  obtain ⟨⟨E₁, hE₁⟩, uniq₁⟩ := descend hn hn' u₁ u₂ v₁ c₁ hc₁ κ₁ (e.hom ≫ c₂) hψ₁ hψpol₁
  obtain ⟨⟨E₂, hE₂⟩, uniq₂⟩ := descend hn hn' u₂ u₁ v₂ c₂ hc₂ κ₂ (e.inv ≫ c₁) hψ₂ hψpol₂
  have h12 : E₁ ≫ E₂ = 𝟙 _ := uniq₁ _ _ (by
    rw [← Category.assoc, hE₁, Category.assoc, hE₂, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id])
  have h21 : E₂ ≫ E₁ = 𝟙 _ := uniq₂ _ _ (by
    rw [← Category.assoc, hE₂, Category.assoc, hE₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id])
  let E : u₁.A ≅ u₂.A := ⟨E₁, E₂, h12, h21⟩
  have hEf : E.hom ≫ u₂.f = u₁.f := uniq₁ _ _ (by
    show c₁ ≫ E₁ ≫ u₂.f = c₁ ≫ u₁.f
    rw [← Category.assoc, hE₁, Category.assoc, hc₂.sq.w, ← Category.assoc, he, hc₁.sq.w])
  refine ⟨E, hEf, ?_, ?_, ?_⟩
  ·
    intro T t x y
    apply baseChange_epi (S' := S') t
    set π := pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap S S'))) with hπdef
    set σ := pullback.snd t (Spec.map (CommRingCat.ofHom (algebraMap S S'))) with hσdef
    have hπ : π ≫ t = σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := pullback.condition
    have wx : (π ≫ x.1) ≫ u₁.f = σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := by rw [Category.assoc, x.2, hπ]
    have wy : (π ≫ y.1) ≫ u₁.f = σ ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) := by rw [Category.assoc, y.2, hπ]
    let xt : SchemeHomOver σ v₁.f := ⟨hc₁.sq.lift (π ≫ x.1) σ wx, hc₁.sq.lift_snd _ _ _⟩
    let yt : SchemeHomOver σ v₁.f := ⟨hc₁.sq.lift (π ≫ y.1) σ wy, hc₁.sq.lift_snd _ _ _⟩
    have hxt : xt.1 ≫ c₁ = π ≫ x.1 := hc₁.sq.lift_fst _ _ _
    have hyt : yt.1 ≫ c₁ = π ≫ y.1 := hc₁.sq.lift_fst _ _ _
    have A := congrArg Subtype.val (u₁.L.mul_natural t (π ≫ t) π rfl x y)
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at A
    have B : (u₁.L.mul (π ≫ t) (schemeHomOverComp π rfl x) (schemeHomOverComp π rfl y)).1 =
        (v₁.L.mul σ xt yt).1 ≫ c₁ := by
      rw [hc₁.mul]
      exact mul_val_congr' u₁.L hπ _ _ _ _
        (show π ≫ x.1 = xt.1 ≫ c₁ by rw [hxt]) (show π ≫ y.1 = yt.1 ≫ c₁ by rw [hyt])
    have C := hψ₁.mul σ xt yt
    have D := fun (X Y : SchemeHomOver t u₂.f) => congrArg Subtype.val (u₂.L.mul_natural t (π ≫ t) π rfl X Y)
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at D
    show π ≫ (u₁.L.mul t x y).1 ≫ E₁ = π ≫ _
    rw [← Category.assoc π, A, B, Category.assoc, hE₁, C, D]
    exact mul_val_congr' u₂.L hπ.symm _ _ _ _
      (show xt.1 ≫ e.hom ≫ c₂ = π ≫ (x.1 ≫ E₁) by rw [← hE₁, ← Category.assoc, hxt, Category.assoc])
      (show yt.1 ≫ e.hom ≫ c₂ = π ≫ (y.1 ≫ E₁) by rw [← hE₁, ← Category.assoc, hyt, Category.assoc])
  ·
    intro i
    apply specMap_epi (S' := S')
    show _ ≫ (u₁.P i).1 ≫ E₁ = _
    rw [← Category.assoc, ← hc₁.lev i, Category.assoc, hE₁]
    exact hψ₁.lev i
  ·
    have hz : (u₁.L.one (𝟙 _)).1 ≫ E₁ = (u₂.L.one (𝟙 _)).1 := by
      apply specMap_epi (S' := S')
      rw [← Category.assoc, ← unit_g u₁.L v₁.L _ c₁ hc₁.sq hc₁.mul, Category.assoc, hE₁]
      exact unit_g u₂.L v₁.L _ (e.hom ≫ c₂) hψ₁.sq hψ₁.mul
    obtain ⟨r₂⟩ := hrig₂
    have hLe : Nonempty ((Scheme.Modules.pullback (u₁.L.one (𝟙 _)).1).obj ((Scheme.Modules.pullback E₁).obj u₂.pol) ≅
        SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf) :=
      ⟨(pbComp _ E₁ u₂.pol).symm ≪≫ (Scheme.Modules.pullbackCongr hz).app u₂.pol ≪≫ r₂⟩
    have hloc : LocIso v₁.f ((Scheme.Modules.pullback c₁).obj ((Scheme.Modules.pullback E₁).obj u₂.pol))
        ((Scheme.Modules.pullback c₁).obj u₁.pol) :=
      (LocIso.of_iso ((pbComp c₁ E₁ u₂.pol).symm ≪≫ (Scheme.Modules.pullbackCongr hE₁).app u₂.pol)).trans
        (hψpol₁.trans (LocIso.of_iso κ₁.symm))
    obtain ⟨ι⟩ := AlgebraicGeometry.PolarisedAbelianScheme.nonempty_iso_of_pullback_locally_iso_of_faithfullyFlat_of_rigidified
      u₁ v₁ c₁ hc₁.sq ((Scheme.Modules.pullback E₁).obj u₂.pol) u₁.pol (u₂.pol_isInvertible.pullback E₁) u₁.pol_isInvertible
      hLe hrig₁ hloc
    exact LocIso.of_iso ι

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

noncomputable section

namespace PolarisedIsoFlatDescent

def trivPullback {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {N : (Spec (CommRingCat.of A)).Modules}
    (e : N ≅ SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj N ≅ SheafOfModules.unit (Spec (CommRingCat.of B)).ringCatSheaf :=
  (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _

theorem step {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (u u' : PolarisedAbelianScheme g d n S)
    (H : ∀ (P : Type) [CommRing P] [Algebra S P] [Module.FaithfullyFlat S P]
      (a a' : PolarisedAbelianScheme g d n P),
      PolarisedAbelianScheme.IsPullback (algebraMap S P) u a → PolarisedAbelianScheme.IsPullback (algebraMap S P) u' a' →
      Nonempty ((Scheme.Modules.pullback (a.L.one (𝟙 _)).1).obj a.pol ≅ SheafOfModules.unit (Spec (CommRingCat.of P)).ringCatSheaf) →
      PolarisedAbelianScheme.Iso a a') :
    PolarisedAbelianScheme.Iso u u' := by
  classical
  obtain ⟨k, r, hr, -, hff, ⟨triv⟩⟩ := AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_finite_away_cover_trivial
    ((Scheme.Modules.pullback (u.L.one (𝟙 _)).1).obj u.pol) (u.pol_isInvertible.pullback _)
  have := hff
  obtain ⟨a, ha⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u
  obtain ⟨a', ha'⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u'
  have hrig := PolarisedAbelianScheme.IsPullback.nonempty_pullback_one_pol_iso_unit_of_pullback _ u a ha ⟨triv⟩
  exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_pi_localizationAway_of_three_le hn hn' r hr u u' a a' ha ha'
    (H _ a a' ha ha' hrig)

end PolarisedIsoFlatDescent

open PolarisedIsoFlatDescent in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S')
    (h₁ : PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁)
    (h₂ : PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂)
    (h : PolarisedAbelianScheme.Iso v₁ v₂) :
    PolarisedAbelianScheme.Iso u₁ u₂ := by
  classical
  have REFL := (@AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans g d n)

  refine PolarisedIsoFlatDescent.step hn hn' u₁ u₂ fun P _ _ _ a₁ a₂ ha₁ ha₂ hrig₁ => ?_

  have hnP : IsUnit ((n : ℕ) : P) := by simpa only [map_natCast] using hn'.map (algebraMap S P)
  refine (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := d) (n := n)).2.1 _ _
    (PolarisedIsoFlatDescent.step hn hnP a₂ a₁ fun Q _ _ _ b₂ b₁ hb₂ hb₁ hrig₂ => ?_)

  have hnQ : IsUnit ((n : ℕ) : Q) := by simpa only [map_natCast] using hnP.map (algebraMap P Q)
  obtain ⟨r₁⟩ := hrig₁
  have hrig₁' : Nonempty ((Scheme.Modules.pullback (b₁.L.one (𝟙 _)).1).obj b₁.pol ≅
      SheafOfModules.unit (Spec (CommRingCat.of Q)).ringCatSheaf) :=
    PolarisedAbelianScheme.IsPullback.nonempty_pullback_one_pol_iso_unit_of_pullback _ a₁ b₁ hb₁ ⟨PolarisedIsoFlatDescent.trivPullback _ r₁⟩
  let : Algebra S Q := ((algebraMap P Q).comp (algebraMap S P)).toAlgebra
  have : IsScalarTower S P Q := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.FaithfullyFlat S Q := Module.FaithfullyFlat.trans S P Q

  obtain ⟨c₁, hc₁⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap Q (Q ⊗[S] S')) b₁
  obtain ⟨c₂, hc₂⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap Q (Q ⊗[S] S')) b₂
  obtain ⟨v₁', hv₁'⟩ := PolarisedAbelianScheme.exists_isPullback
    (Algebra.TensorProduct.includeRight : S' →ₐ[S] Q ⊗[S] S').toRingHom v₁
  obtain ⟨v₂', hv₂'⟩ := PolarisedAbelianScheme.exists_isPullback
    (Algebra.TensorProduct.includeRight : S' →ₐ[S] Q ⊗[S] S').toRingHom v₂

  have E : (algebraMap Q (Q ⊗[S] S')).comp ((algebraMap P Q).comp (algebraMap S P)) =
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] Q ⊗[S] S').toRingHom.comp (algebraMap S S') := by
    ext s
    have h1 : (algebraMap Q (Q ⊗[S] S')) ((algebraMap P Q) ((algebraMap S P) s)) = algebraMap S (Q ⊗[S] S') s := by
      rw [← IsScalarTower.algebraMap_apply S P Q, ← IsScalarTower.algebraMap_apply S Q (Q ⊗[S] S')]
    have h2 := (Algebra.TensorProduct.includeRight : S' →ₐ[S] Q ⊗[S] S').commutes s
    exact h1.trans h2.symm
  have Obj6 := (@AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id g d n S (Q ⊗[S] S') _ _).1
  have hu₁c₁ := Obj6 _ _ u₁ c₁ E
    (PolarisedAbelianScheme.IsPullback.trans _ _ u₁ b₁ c₁ (PolarisedAbelianScheme.IsPullback.trans _ _ u₁ a₁ b₁ ha₁ hb₁) hc₁)
  have hu₂c₂ := Obj6 _ _ u₂ c₂ E
    (PolarisedAbelianScheme.IsPullback.trans _ _ u₂ b₂ c₂ (PolarisedAbelianScheme.IsPullback.trans _ _ u₂ a₂ b₂ ha₂ hb₂) hc₂)
  have hu₁v₁' := PolarisedAbelianScheme.IsPullback.trans _ _ u₁ v₁ v₁' h₁ hv₁'
  have hu₂v₂' := PolarisedAbelianScheme.IsPullback.trans _ _ u₂ v₂ v₂' h₂ hv₂'
  have i₁ : PolarisedAbelianScheme.Iso c₁ v₁' := PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ u₁ c₁ v₁' hu₁c₁ hu₁v₁'
  have i₂ : PolarisedAbelianScheme.Iso c₂ v₂' := PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ u₂ c₂ v₂' hu₂c₂ hu₂v₂'
  have i₁₂ : PolarisedAbelianScheme.Iso v₁' v₂' := PolarisedAbelianScheme.Iso.baseChange _ v₁ v₂ v₁' v₂' h hv₁' hv₂'
  have RST := (@AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans g d n (Q ⊗[S] S') _)
  have ic : PolarisedAbelianScheme.Iso c₁ c₂ := RST.2.2 _ _ _ i₁ (RST.2.2 _ _ _ i₁₂ (RST.2.1 _ _ i₂))

  exact (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := d) (n := n)).2.1 _ _
    (AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le_of_rigidified hn hnQ
      (Q ⊗[S] S') b₁ b₂ hrig₁' hrig₂ c₁ c₂ hc₁ hc₂ ic)

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le
end FermatProofs
