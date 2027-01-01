import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.RepresentabilityAlgebraicallyClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Rigidity.RigidityLemmaFactorization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialFromPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProper.ConnectingPointsProper
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2


universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian"

namespace TheoremOfTheCubeCurve

section Triv

variable {S T V : Scheme.{u}}

def Triv (φ : S ⟶ T) (A : T.Modules) : Prop :=
  Nonempty ((Scheme.Modules.pullback φ).obj A ≅ 𝟙_ _)

theorem triv_congr {φ ψ : S ⟶ T} (h : φ = ψ) (A : T.Modules) : Triv φ A ↔ Triv ψ A := by
  subst h; exact Iff.rfl

theorem triv_comp_iff (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    Triv (φ ≫ ψ) A ↔ Triv φ ((Scheme.Modules.pullback ψ).obj A) :=
  ⟨fun h => ⟨(Scheme.Modules.pullbackComp φ ψ).app A ≪≫ h.some⟩,
    fun h => ⟨((Scheme.Modules.pullbackComp φ ψ).app A).symm ≪≫ h.some⟩⟩

theorem Triv.of_iso_unit (φ : S ⟶ T) {A : T.Modules} (e : A ≅ 𝟙_ _) : Triv φ A :=
  ⟨(Scheme.Modules.pullback φ).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso φ⟩

theorem Triv.comp (φ : S ⟶ T) {ψ : T ⟶ V} {A : V.Modules} (h : Triv ψ A) : Triv (φ ≫ ψ) A :=
  (triv_comp_iff φ ψ A).mpr (Triv.of_iso_unit φ h.some)

def pbComp (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    (Scheme.Modules.pullback (φ ≫ ψ)).obj A ≅
      (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback ψ).obj A) :=
  ((Scheme.Modules.pullbackComp φ ψ).app A).symm

def pullbackCongrObjIso {φ ψ : S ⟶ T} (h : φ = ψ) (A : T.Modules) :
    (Scheme.Modules.pullback φ).obj A ≅ (Scheme.Modules.pullback ψ).obj A :=
  (Scheme.Modules.pullbackCongr h).app A

end Triv

section Slices

variable {k : Type u} [Field k]

local notation "Sk" => Spec (CommRingCat.of k)

abbrev slice₁ (X W : Over Sk) (x : 𝟙_ (Over Sk) ⟶ X) : W ⟶ X ⊗ W := lift (toUnit W ≫ x) (𝟙 W)

abbrev slice₂ (V Y W : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) : V ⊗ W ⟶ V ⊗ Y ⊗ W :=
  lift (fst V W) (lift (toUnit (V ⊗ W) ≫ y) (snd V W))

abbrev slice₃ (V W Z : Over Sk) (z : 𝟙_ (Over Sk) ⟶ Z) : V ⊗ W ⟶ V ⊗ W ⊗ Z :=
  lift (fst V W) (lift (snd V W) (toUnit (V ⊗ W) ≫ z))

theorem whiskerLeft_whiskerLeft (C Y Z : Over Sk) (z : 𝟙_ (Over Sk) ⟶ Z) :
    C ◁ (Y ◁ z) = (C ◁ fst Y (𝟙_ (Over Sk))) ≫ slice₃ C Y Z z := by
  have hs : snd Y (𝟙_ (Over Sk)) = toUnit _ := toUnit_unique _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hs]

theorem whiskerLeft_lift (C Y Z : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) (z : 𝟙_ (Over Sk) ⟶ Z) :
    C ◁ (lift y z) = (C ◁ y) ≫ slice₃ C Y Z z := by
  have hs : snd C (𝟙_ (Over Sk)) = toUnit _ := toUnit_unique _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hs]

theorem whiskerLeft_slice₁ (C Y Z : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) :
    C ◁ slice₁ Y Z y = slice₂ C Y Z y := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem lift_toUnit_eq (Y Z : Over Sk) (z : 𝟙_ (Over Sk) ⟶ Z) :
    lift (𝟙 Y) (toUnit Y ≫ z) = lift (𝟙 Y) (toUnit Y) ≫ (Y ◁ z) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

end Slices

section InCut

variable {k : Type u} [Field k] {C T : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c} {t : T ⟶ Spec (CommRingCat.of k)}

theorem fibrewiseAlgEquivZero_of_pullbackAlong_point [LocallyOfFiniteType t] [GeometricallyIntegral t]
    (N : RigidifiedLineBundle c ε t) (τ₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) t)
    (h₀ : Nonempty ((N.pullbackAlong τ₀).L ≅
      SheafOfModules.unit (pullback c (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf)) :
    FibrewiseAlgEquivZero N := by
  intro K _ _ s
  change IsAlgEquivZero (pullback.snd (pullback.snd c t) s)
    ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj N.L)
  obtain ⟨σ, hσ⟩ : ∃ σ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k), s ≫ t = σ := ⟨_, rfl⟩

  have cCT : pullback.fst c t ≫ c = pullback.snd c t ≫ t := pullback.condition
  have cA : pullback.fst (pullback.snd c t) s ≫ pullback.snd c t = pullback.snd (pullback.snd c t) s ≫ s :=
    pullback.condition
  have cT' : pullback.fst t σ ≫ t = pullback.snd t σ ≫ σ := pullback.condition
  have cAh : pullback.fst (pullback.snd (pullback.snd c t) s) (pullback.snd t σ) ≫ pullback.snd (pullback.snd c t) s =
      pullback.snd (pullback.snd (pullback.snd c t) s) (pullback.snd t σ) ≫ pullback.snd t σ := pullback.condition
  have cA1 : pullback.fst (pullback.snd (pullback.snd c t) s) (𝟙 (Spec (CommRingCat.of K))) ≫
      pullback.snd (pullback.snd c t) s =
      pullback.snd (pullback.snd (pullback.snd c t) s) (𝟙 (Spec (CommRingCat.of K))) ≫ 𝟙 _ := pullback.condition

  have hw : (pullback.fst (pullback.snd (pullback.snd c t) s) (pullback.snd t σ) ≫
      pullback.fst (pullback.snd c t) s ≫ pullback.fst c t) ≫ c =
      (pullback.snd (pullback.snd (pullback.snd c t) s) (pullback.snd t σ) ≫ pullback.fst t σ) ≫ t := by
    simp only [Category.assoc]
    rw [cCT, reassoc_of% cA, hσ, reassoc_of% cAh, cT']
  let Pm : pullback (pullback.snd (pullback.snd c t) s) (pullback.snd t σ) ⟶ pullback c t :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst (pullback.snd c t) s ≫ pullback.fst c t)
      (pullback.snd _ _ ≫ pullback.fst t σ) hw

  let t₁ : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (pullback.snd t σ) :=
    ⟨pullback.lift s (𝟙 _) (by rw [hσ, Category.id_comp]), pullback.lift_snd _ _ _⟩
  let t₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (pullback.snd t σ) :=
    ⟨pullback.lift (σ ≫ τ₀.1) (𝟙 _) (by rw [Category.assoc, τ₀.2, Category.comp_id, Category.id_comp]),
      pullback.lift_snd _ _ _⟩

  have hρ : (pullback.fst (pullback.snd (pullback.snd c t) s) (𝟙 (Spec (CommRingCat.of K))) ≫
      pullback.fst (pullback.snd c t) s ≫ pullback.fst c t) ≫ c =
      (pullback.snd (pullback.snd (pullback.snd c t) s) (𝟙 (Spec (CommRingCat.of K))) ≫ σ) ≫ 𝟙 _ := by
    simp only [Category.assoc, Category.comp_id]
    rw [cCT, reassoc_of% cA, hσ, reassoc_of% cA1]
  let rho : pullback (pullback.snd (pullback.snd c t) s) (𝟙 (Spec (CommRingCat.of K))) ⟶
      pullback c (𝟙 (Spec (CommRingCat.of k))) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst (pullback.snd c t) s ≫ pullback.fst c t)
      (pullback.snd _ _ ≫ σ) hρ
  have E0 : baseChangeSnd (pullback.snd (pullback.snd c t) s) t₀ ≫ Pm = rho ≫ baseChangeSnd c τ₀ := by
    apply pullback.hom_ext <;>
      simp only [baseChangeSnd, Pm, rho, t₀, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
  have E1 : baseChangeSnd (pullback.snd (pullback.snd c t) s) t₁ ≫ Pm =
      pullback.fst (pullback.snd (pullback.snd c t) s) (𝟙 (Spec (CommRingCat.of K))) ≫
        pullback.fst (pullback.snd c t) s := by
    apply pullback.hom_ext
    · simp only [baseChangeSnd, Pm, t₁, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    · simp only [baseChangeSnd, Pm, t₁, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc]
      rw [cA, reassoc_of% cA1]
  refine ⟨pullback t σ, pullback.snd t σ, inferInstance, inferInstance, (Scheme.Modules.pullback Pm).obj N.L,
    N.isInvertible.pullback Pm, t₀, t₁, ⟨?_⟩, ⟨?_⟩⟩
  · exact (pbComp _ _ N.L).symm ≪≫ pullbackCongrObjIso E0 N.L ≪≫ pbComp _ _ N.L ≪≫
      (Scheme.Modules.pullback rho).mapIso h₀.some ≪≫ Scheme.Modules.pullbackUnitIso rho
  · exact (pbComp _ _ N.L).symm ≪≫ pullbackCongrObjIso E1 N.L ≪≫ pbComp _ _ N.L

end InCut

section Classify

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {P : SubPicCondition c ε} {D : RelativePic0Candidate R c}

def pullbackAlongPostCompIso {T T' T'' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} {t'' : T'' ⟶ Spec (CommRingCat.of R)}
    (N : RigidifiedLineBundle c ε t) (φ : SchemeHomOver t' t) (ψ : SchemeHomOver t'' t') :
    (N.pullbackAlong (postComp φ ψ)).L ≅ ((N.pullbackAlong φ).pullbackAlong ψ).L :=
  pullbackCongrObjIso (baseChangeSnd_comp c φ ψ).symm N.L ≪≫ pbComp _ _ N.L

theorem poincare_pullbackAlong_trivial_of_eq (h : RepresentsRelSubPic c ε P D) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (g : SchemeHomOver t D.toBase) (hg : g.1 = t ≫ D.zeroSection) :
    Nonempty ((h.poincare.pullbackAlong g).L ≅ SheafOfModules.unit (pullback c t).ringCatSheaf) := by
  let z : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
  let τ : SchemeHomOver t (𝟙 (Spec (CommRingCat.of R))) := ⟨t, Category.comp_id t⟩
  have hg' : g = postComp z τ := Subtype.ext hg
  subst hg'
  obtain ⟨e⟩ := RigidifiedLineBundle.pullbackAlong_congr τ h.zero
  exact ⟨pullbackAlongPostCompIso h.poincare z τ ≪≫ e ≪≫ Scheme.Modules.pullbackUnitIso _⟩

theorem comp_classify_eq_zero (h : RepresentsRelSubPic c ε P D) {T T' : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (N : RigidifiedLineBundle c ε t) (hN : P.P t N) (ψ : SchemeHomOver t' t)
    (hψ : Nonempty ((N.pullbackAlong ψ).L ≅ SheafOfModules.unit (pullback c t').ringCatSheaf)) :
    ψ.1 ≫ (h.classify t N hN).1 = t' ≫ D.zeroSection := by
  let κ := h.classify t N hN
  let g₁ : SchemeHomOver t' D.toBase := postComp κ ψ
  let g₀ : SchemeHomOver t' D.toBase :=
    ⟨t' ≫ D.zeroSection, by rw [Category.assoc, D.zeroSection_toBase, Category.comp_id]⟩
  have hcl := h.classify_spec t N hN
  obtain ⟨e₁⟩ := RigidifiedLineBundle.pullbackAlong_congr ψ hcl
  obtain ⟨e₀⟩ := poincare_pullbackAlong_trivial_of_eq h g₀ rfl
  have := h.ext_of_iso t' g₁ g₀
    ⟨pullbackAlongPostCompIso h.poincare κ ψ ≪≫ e₁ ≪≫ hψ.some ≪≫ e₀.symm⟩
  exact congrArg Subtype.val this

end Classify

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

local notation "Sk" => Spec (CommRingCat.of k)

variable (C Y Z : Over (Spec (CommRingCat.of k)))
  [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] [IsProper Y.hom] [IsIntegral Y.left]
  [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
  (c₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
  (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
  (L : (C ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
  (h₁ : Triv (slice₁ C (Y ⊗ Z) c₀).left L) (h₂ : Triv (slice₂ C Y Z y₀).left L)
  (h₃ : Triv (slice₃ C Y Z z₀).left L)

include hL h₁ h₂ h₃ in

theorem main : Nonempty (L ≅ 𝟙_ _) := by

  let c : C.left ⟶ Sk := C.hom
  let T : Over Sk := Y ⊗ Z
  let ε : SchemeHomOver (𝟙 Sk) c := ⟨c₀.left, Over.w c₀⟩
  let M : RigidifiedLineBundle c ε T.hom := ⟨L, hL, h₁⟩

  have : LocallyOfFiniteType T.hom := by
    change LocallyOfFiniteType (pullback.fst Y.hom Z.hom ≫ Y.hom); infer_instance
  have : IsIntegral T.left := by
    have : GeometricallyIntegral Y.hom := geometricallyIntegral_of_isAlgClosed Y.hom
    have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
    have : LocallyOfFinitePresentation Y.hom := inferInstance
    change IsIntegral (pullback Y.hom Z.hom); infer_instance
  have : GeometricallyIntegral T.hom := geometricallyIntegral_of_isAlgClosed T.hom

  let τ₀ : 𝟙_ (Over Sk) ⟶ T := lift y₀ z₀
  have hτ₀ : Triv (C ◁ τ₀).left L := by
    have e : (C ◁ τ₀).left = ((C ◁ y₀) ≫ slice₃ C Y Z z₀).left := by rw [← whiskerLeft_lift]
    rw [triv_congr e L]
    exact Triv.comp _ h₃
  have hcut : (algEquivZeroCut c ε).P T.hom M :=
    fibrewiseAlgEquivZero_of_pullbackAlong_point M ⟨τ₀.left, Over.w τ₀⟩ hτ₀

  obtain ⟨D, ⟨hrep⟩, -, hDpr, -⟩ := exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed k c ε
  have : IsProper D.toBase := hDpr
  let κ : SchemeHomOver T.hom D.toBase := hrep.classify T.hom M hcut

  have hY : (Y ◁ z₀).left ≫ κ.1 = (Y ⊗ 𝟙_ (Over Sk)).hom ≫ D.zeroSection := by
    refine comp_classify_eq_zero hrep M hcut ⟨(Y ◁ z₀).left, Over.w _⟩ ?_
    change Triv (C ◁ (Y ◁ z₀)).left L
    rw [whiskerLeft_whiskerLeft, Over.comp_left]
    exact Triv.comp _ h₃
  have hZ : (slice₁ Y Z y₀).left ≫ κ.1 = Z.hom ≫ D.zeroSection := by
    refine comp_classify_eq_zero hrep M hcut ⟨(slice₁ Y Z y₀).left, Over.w _⟩ ?_
    change Triv (C ◁ slice₁ Y Z y₀).left L
    rw [whiskerLeft_slice₁]
    exact h₂

  have : IsReduced (pullback Y.hom Z.hom) := by
    change IsReduced T.left; infer_instance
  have hcontr : (lift (𝟙 Y) (toUnit Y ≫ z₀) : Y ⟶ Y ⊗ Z).left ≫ κ.1 = Y.hom ≫ D.zeroSection := by
    rw [lift_toUnit_eq, Over.comp_left, Category.assoc, hY, ← Category.assoc]
    congr 1
    exact Over.w (lift (𝟙 Y) (toUnit Y))
  obtain ⟨g, hg⟩ := exists_eq_pullback_snd_comp_of_isProper Y.hom Z.hom D.toBase κ.1 κ.2
    z₀.left (Over.w z₀) D.zeroSection hcontr

  have hgz : g = Z.hom ≫ D.zeroSection := by
    have e : (slice₁ Y Z y₀).left ≫ pullback.snd Y.hom Z.hom = 𝟙 _ := by
      change (slice₁ Y Z y₀ ≫ snd Y Z).left = (𝟙 Z : Z ⟶ Z).left
      rw [CartesianMonoidalCategory.lift_snd]
    have e1 : (slice₁ Y Z y₀).left ≫ κ.1 = ((slice₁ Y Z y₀).left ≫ pullback.snd Y.hom Z.hom) ≫ g := by
      rw [hg]; exact (Category.assoc _ _ _).symm
    rw [e, Category.id_comp] at e1
    exact e1.symm.trans hZ
  have hκ : κ.1 = T.hom ≫ D.zeroSection := by
    rw [hg, hgz]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.zeroSection) (Over.w (snd Y Z)))

  obtain ⟨e₁⟩ := hrep.classify_spec T.hom M hcut
  obtain ⟨e₀⟩ := poincare_pullbackAlong_trivial_of_eq hrep κ hκ
  exact ⟨e₁.symm ≪≫ e₀⟩

end Main

end TheoremOfTheCubeCurve

end

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] (C Y Z : Over (Spec (CommRingCat.of k)))
    [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] [IsProper Y.hom] [IsIntegral Y.left]
    [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
    (c₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (L : (C ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h₁ : Nonempty ((Scheme.Modules.pullback
      (lift (toUnit (Y ⊗ Z) ≫ c₀) (𝟙 (Y ⊗ Z)) : Y ⊗ Z ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback
      (lift (fst C Z) (lift (toUnit (C ⊗ Z) ≫ y₀) (snd C Z)) : C ⊗ Z ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback
      (lift (fst C Y) (lift (snd C Y) (toUnit (C ⊗ Y) ≫ z₀)) : C ⊗ Y ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _)) :
    Nonempty (L ≅ 𝟙_ _) :=
  TheoremOfTheCubeCurve.main k C Y Z c₀ y₀ z₀ L hL h₁ h₂ h₃
end S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry CartesianMonoidalCategory

theorem AlgebraicGeometry.Scheme.Modules.nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] (C Y Z : Over (Spec (CommRingCat.of k)))
    [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] [IsProper Y.hom] [IsIntegral Y.left]
    [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
    (c₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ C) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (L : (C ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h₁ : Nonempty ((Scheme.Modules.pullback
      (lift (toUnit (Y ⊗ Z) ≫ c₀) (𝟙 (Y ⊗ Z)) : Y ⊗ Z ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback
      (lift (fst C Z) (lift (toUnit (C ⊗ Z) ≫ y₀) (snd C Z)) : C ⊗ Z ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback
      (lift (fst C Y) (lift (snd C Y) (toUnit (C ⊗ Y) ≫ z₀)) : C ⊗ Y ⟶ C ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _)) :
    Nonempty (L ≅ 𝟙_ _) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2


universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry.RelPicard NeronModelInfra"

namespace TheoremOfTheCube

section Triv

variable {S T V : Scheme.{u}}

def Triv (φ : S ⟶ T) (A : T.Modules) : Prop :=
  Nonempty ((Scheme.Modules.pullback φ).obj A ≅ 𝟙_ _)

theorem triv_congr {φ ψ : S ⟶ T} (h : φ = ψ) (A : T.Modules) : Triv φ A ↔ Triv ψ A := by
  subst h; exact Iff.rfl

theorem triv_comp_iff (φ : S ⟶ T) (ψ : T ⟶ V) (A : V.Modules) :
    Triv (φ ≫ ψ) A ↔ Triv φ ((Scheme.Modules.pullback ψ).obj A) :=
  ⟨fun h => ⟨(Scheme.Modules.pullbackComp φ ψ).app A ≪≫ h.some⟩,
    fun h => ⟨((Scheme.Modules.pullbackComp φ ψ).app A).symm ≪≫ h.some⟩⟩

theorem Triv.of_iso_unit (φ : S ⟶ T) {A : T.Modules} (e : A ≅ 𝟙_ _) : Triv φ A :=
  ⟨(Scheme.Modules.pullback φ).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso φ⟩

theorem Triv.comp (φ : S ⟶ T) {ψ : T ⟶ V} {A : V.Modules} (h : Triv ψ A) : Triv (φ ≫ ψ) A :=
  (triv_comp_iff φ ψ A).mpr (Triv.of_iso_unit φ h.some)

theorem triv_id_iff (A : T.Modules) : Triv (𝟙 T) A ↔ Nonempty (A ≅ 𝟙_ _) :=
  ⟨fun h => ⟨((Scheme.Modules.pullbackId T).app A).symm ≪≫ h.some⟩,
    fun h => ⟨(Scheme.Modules.pullbackId T).app A ≪≫ h.some⟩⟩

end Triv

section Slices

variable {k : Type u} [Field k]

local notation "Sk" => Spec (CommRingCat.of k)

abbrev slice₁ (X W : Over Sk) (x : 𝟙_ (Over Sk) ⟶ X) : W ⟶ X ⊗ W := lift (toUnit W ≫ x) (𝟙 W)

abbrev slice₂ (V Y W : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) : V ⊗ W ⟶ V ⊗ Y ⊗ W :=
  lift (fst V W) (lift (toUnit (V ⊗ W) ≫ y) (snd V W))

abbrev slice₃ (V W Z : Over Sk) (z : 𝟙_ (Over Sk) ⟶ Z) : V ⊗ W ⟶ V ⊗ W ⊗ Z :=
  lift (fst V W) (lift (snd V W) (toUnit (V ⊗ W) ≫ z))

abbrev swap (X Y Z : Over Sk) : Y ⊗ (X ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

theorem swap_swap (X Y Z : Over Sk) : swap Y X Z ≫ swap X Y Z = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₁_swap (X Y Z : Over Sk) (y : 𝟙_ (Over Sk) ⟶ Y) :
    slice₁ Y (X ⊗ Z) y ≫ swap X Y Z = slice₂ X Y Z y := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₁_whiskerRight {C X : Over Sk} (W : Over Sk) (ψ : C ⟶ X) (p : 𝟙_ (Over Sk) ⟶ C) :
    slice₁ C W p ≫ (ψ ▷ W) = slice₁ X W (p ≫ ψ) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₂_whiskerRight {C X : Over Sk} (Y Z : Over Sk) (ψ : C ⟶ X) (y : 𝟙_ (Over Sk) ⟶ Y) :
    slice₂ C Y Z y ≫ (ψ ▷ (Y ⊗ Z)) = (ψ ▷ Z) ≫ slice₂ X Y Z y := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem slice₃_whiskerRight {C X : Over Sk} (Y Z : Over Sk) (ψ : C ⟶ X) (z : 𝟙_ (Over Sk) ⟶ Z) :
    slice₃ C Y Z z ≫ (ψ ▷ (Y ⊗ Z)) = (ψ ▷ Y) ≫ slice₃ X Y Z z := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

theorem whiskerLeft_swap (X Y Z : Over Sk) (τ : 𝟙_ (Over Sk) ⟶ X ⊗ Z) :
    (Y ◁ τ) ≫ swap X Y Z = (Y ◁ (τ ≫ snd X Z)) ≫ slice₁ X (Y ⊗ Z) (τ ≫ fst X Z) := by
  have hs : snd Y (𝟙_ (Over Sk)) = toUnit _ := toUnit_unique _ _
  apply CartesianMonoidalCategory.hom_ext
  · simp [hs]
  · apply CartesianMonoidalCategory.hom_ext <;> simp

end Slices

section Main

variable (k : Type u) [Field k] [IsAlgClosed k]

local notation "Sk" => Spec (CommRingCat.of k)

variable (X Y Z : Over (Spec (CommRingCat.of k)))
  [IsProper X.hom] [IsIntegral X.left] [IsProper Y.hom] [IsIntegral Y.left]
  [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsIntegral Z.left]
  (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
  (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
  (L : (X ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
  (h₁ : Triv (slice₁ X (Y ⊗ Z) x₀).left L) (h₂ : Triv (slice₂ X Y Z y₀).left L)
  (h₃ : Triv (slice₃ X Y Z z₀).left L)

include hL h₁ h₂ h₃ in
omit [IsSeparated Z.hom] [QuasiCompact Z.hom] in

theorem stepA (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) : Triv (slice₁ X (Y ⊗ Z) x).left L := by

  let S : Set (Sk ⟶ X.left) := {x' | ∀ hx' : x' ≫ X.hom = 𝟙 _,
    Triv (rigSection X.hom (Y ⊗ Z).hom ⟨x', hx'⟩) L}
  have h0 : x₀.left ∈ S := fun _ => h₁
  suffices hx : x.left ∈ S from hx (Over.w x)
  refine mem_of_isProper_of_forall_smoothProperCurve_mem X.hom S x₀.left (Over.w x₀) h0 ?_ x.left (Over.w x)
  intro C c _ _ _ ψ hψ p q hp hq hpS hqX

  let C' : Over Sk := Over.mk c
  let ψ' : C' ⟶ X := Over.homMk ψ hψ
  let p' : 𝟙_ (Over Sk) ⟶ C' := Over.homMk p hp
  let q' : 𝟙_ (Over Sk) ⟶ C' := Over.homMk q hq
  let Φ : C' ⊗ Y ⊗ Z ⟶ X ⊗ Y ⊗ Z := ψ' ▷ (Y ⊗ Z)
  let L' : (C' ⊗ Y ⊗ Z).left.Modules := (Scheme.Modules.pullback Φ.left).obj L
  have : IsProper C'.hom := ‹IsProper c›
  have : SmoothOfRelativeDimension 1 C'.hom := ‹SmoothOfRelativeDimension 1 c›
  have : IsIntegral C'.left := ‹IsIntegral C›

  have h₁' : Triv (slice₁ C' (Y ⊗ Z) p').left L' := by
    show Triv _ ((Scheme.Modules.pullback Φ.left).obj L)
    rw [← triv_comp_iff, ← Over.comp_left, slice₁_whiskerRight]
    exact hpS (Over.w (p' ≫ ψ'))
  have h₂' : Triv (slice₂ C' Y Z y₀).left L' := by
    show Triv _ ((Scheme.Modules.pullback Φ.left).obj L)
    rw [← triv_comp_iff, ← Over.comp_left, slice₂_whiskerRight, Over.comp_left]
    exact Triv.comp _ h₂
  have h₃' : Triv (slice₃ C' Y Z z₀).left L' := by
    show Triv _ ((Scheme.Modules.pullback Φ.left).obj L)
    rw [← triv_comp_iff, ← Over.comp_left, slice₃_whiskerRight, Over.comp_left]
    exact Triv.comp _ h₃

  have key := Scheme.Modules.nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2
    k C' Y Z p' y₀ z₀ L' (hL.pullback _) h₁' h₂' h₃'

  have e : rigSection X.hom (Y ⊗ Z).hom ⟨q ≫ ψ, hqX⟩ = (slice₁ C' (Y ⊗ Z) q').left ≫ Φ.left := by
    rw [← Over.comp_left, slice₁_whiskerRight]; rfl
  rw [triv_congr e]
  exact (triv_comp_iff _ _ _).mpr (Triv.of_iso_unit _ key.some)

include hL h₁ h₂ h₃ in
omit [IsSeparated Z.hom] [QuasiCompact Z.hom] in

theorem main : Nonempty (L ≅ 𝟙_ _) := by

  let σ : Y ⊗ (X ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) := swap X Y Z
  let Lt : (Limits.pullback Y.hom (X ⊗ Z).hom).Modules := (Scheme.Modules.pullback σ.left).obj L
  let ε : SchemeHomOver (𝟙 Sk) Y.hom := ⟨y₀.left, Over.w y₀⟩

  have hrig : Nonempty ((Scheme.Modules.pullback (rigSection Y.hom (X ⊗ Z).hom ε)).obj Lt ≅
      SheafOfModules.unit (X ⊗ Z).left.ringCatSheaf) := by
    have e : rigSection Y.hom (X ⊗ Z).hom ε ≫ σ.left = (slice₂ X Y Z y₀).left := by
      change (slice₁ Y (X ⊗ Z) y₀ ≫ σ).left = _
      rw [slice₁_swap]
    exact (triv_comp_iff _ _ _).mp ((triv_congr e L).mpr h₂)
  let M : RigidifiedLineBundle Y.hom ε (X ⊗ Z).hom := ⟨Lt, hL.pullback _, hrig⟩

  have : LocallyOfFiniteType (X ⊗ Z).hom := by
    change LocallyOfFiniteType (pullback.fst X.hom Z.hom ≫ X.hom); infer_instance
  have : IsReduced (X ⊗ Z).left := by
    have : GeometricallyIntegral X.hom := geometricallyIntegral_of_isAlgClosed X.hom
    have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
    have : LocallyOfFinitePresentation X.hom := inferInstance
    change IsReduced (Limits.pullback X.hom Z.hom); infer_instance

  have hM : ∀ τ : SchemeHomOver (𝟙 Sk) (X ⊗ Z).hom, Nonempty ((M.pullbackAlong τ).L ≅
      SheafOfModules.unit (Limits.pullback Y.hom (𝟙 Sk)).ringCatSheaf) := by
    intro τ
    let τ' : 𝟙_ (Over Sk) ⟶ X ⊗ Z := Over.homMk τ.1 τ.2
    have hA := stepA k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃ (τ' ≫ fst X Z)
    have e : baseChangeSnd Y.hom τ ≫ σ.left =
        (Y ◁ (τ' ≫ snd X Z)).left ≫ (slice₁ X (Y ⊗ Z) (τ' ≫ fst X Z)).left := by
      change ((Y ◁ τ') ≫ σ).left = ((Y ◁ (τ' ≫ snd X Z)) ≫ slice₁ X (Y ⊗ Z) (τ' ≫ fst X Z)).left
      rw [whiskerLeft_swap]
    change Triv (baseChangeSnd Y.hom τ) ((Scheme.Modules.pullback σ.left).obj L)
    refine (triv_comp_iff _ _ _).mp ?_
    rw [triv_congr e]
    exact Triv.comp _ hA

  have hsee := RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point k Y.hom ε (X ⊗ Z).hom M hM

  have hT : Triv ((swap Y X Z).left ≫ σ.left) L :=
    (triv_comp_iff _ _ _).mpr (Triv.of_iso_unit _ hsee.some)
  have hσ : (swap Y X Z).left ≫ σ.left = 𝟙 _ := by
    change (swap Y X Z ≫ swap X Y Z).left = _
    rw [swap_swap]; rfl
  rw [triv_congr hσ] at hT
  exact (triv_id_iff L).mp hT

end Main

end TheoremOfTheCube

end

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory"

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] (X Y Z : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] [IsIntegral X.left] [IsProper Y.hom] [IsIntegral Y.left]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsIntegral Z.left]
    (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (L : (X ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h₁ : Nonempty ((Scheme.Modules.pullback
      (lift (toUnit (Y ⊗ Z) ≫ x₀) (𝟙 (Y ⊗ Z)) : Y ⊗ Z ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback
      (lift (fst X Z) (lift (toUnit (X ⊗ Z) ≫ y₀) (snd X Z)) : X ⊗ Z ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback
      (lift (fst X Y) (lift (snd X Y) (toUnit (X ⊗ Y) ≫ z₀)) : X ⊗ Y ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _)) :
    Nonempty (L ≅ 𝟙_ _) :=
  TheoremOfTheCube.main k X Y Z x₀ y₀ z₀ L hL h₁ h₂ h₃
end S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry CartesianMonoidalCategory

theorem AlgebraicGeometry.Scheme.Modules.nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2
    (k : Type u) [Field k] [IsAlgClosed k] (X Y Z : Over (Spec (CommRingCat.of k)))
    [IsProper X.hom] [IsIntegral X.left] [IsProper Y.hom] [IsIntegral Y.left]
    [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsIntegral Z.left]
    (x₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y)
    (z₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Z)
    (L : (X ⊗ Y ⊗ Z).left.Modules) (hL : Scheme.Modules.IsInvertible L)
    (h₁ : Nonempty ((Scheme.Modules.pullback
      (lift (toUnit (Y ⊗ Z) ≫ x₀) (𝟙 (Y ⊗ Z)) : Y ⊗ Z ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback
      (lift (fst X Z) (lift (toUnit (X ⊗ Z) ≫ y₀) (snd X Z)) : X ⊗ Z ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _))
    (h₃ : Nonempty ((Scheme.Modules.pullback
      (lift (fst X Y) (lift (snd X Y) (toUnit (X ⊗ Y) ≫ z₀)) : X ⊗ Y ⟶ X ⊗ Y ⊗ Z).left).obj L ≅ 𝟙_ _)) :
    Nonempty (L ≅ 𝟙_ _) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_monoidalV2.solution
end
