import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerClosedSubscheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.ProperFlatPushforwardStructureSheaf
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Equivalence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Tensor
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing.GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "AbelianSchemePropertyBundle schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw RelativeGroupLaw.fstPoint RelativeGroupLaw.sndPoint RelativeGroupLaw.mulRight RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer AbelianSchemePropertyBundle.geometricallyIntegral"
namespace KRepNoethAux
p2m_open "GoodReductionJacobian"

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}

theorem mul_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of S)} (h : t = t')
    (P Q : SchemeHomOver t f) (P' Q' : SchemeHomOver t' f) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul t P Q).1 = (L.mul t' P' Q').1 := by
  subst h
  obtain ⟨P, hP0⟩ := P; obtain ⟨Q, hQ0⟩ := Q; obtain ⟨P', hP1⟩ := P'; obtain ⟨Q', hQ1⟩ := Q'
  simp only at hP hQ
  subst hP; subst hQ
  rfl

theorem locIsoOnBase_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R))
    {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

theorem locIsoOnBase_pullback_of_isInvertible_base {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of R)) {N : (Spec (CommRingCat.of R)).Modules} (hN : Scheme.Modules.IsInvertible N) :
    LocIsoOnBase g ((Scheme.Modules.pullback g).obj N) (𝟙_ _) := by
  intro s
  obtain ⟨U, hs, ⟨e⟩⟩ := hN.exists_trivialization s
  refine ⟨U, hs, ⟨?_⟩⟩
  refine (Scheme.Modules.pullbackComp (g ⁻¹ᵁ U).ι g).app N ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι g U).symm).app N ≪≫
    ((Scheme.Modules.pullbackComp (g ∣_ U) U.ι).app N).symm ≪≫
    (Scheme.Modules.pullback (g ∣_ U)).mapIso e ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso (g ∣_ U) ≪≫
    (Scheme.Modules.pullbackTensorUnitObjIso (g ⁻¹ᵁ U).ι).symm

theorem nonempty_tensor_dual_iso_unit {X : Scheme.{u}} {Q : X.Modules} (hQ : Scheme.Modules.IsInvertible Q) :
    Nonempty (Q ⊗ Scheme.Modules.dual Q ≅ 𝟙_ _) :=
  hQ.dual_monoidalV2.2

theorem nonempty_dual_tensor_iso_unit {X : Scheme.{u}} {Q : X.Modules} (hQ : Scheme.Modules.IsInvertible Q) :
    Nonempty (Scheme.Modules.dual Q ⊗ Q ≅ 𝟙_ _) := by
  obtain ⟨-, ⟨d⟩⟩ := hQ.dual_monoidalV2
  exact ⟨β_ _ _ ≪≫ d⟩

theorem nonempty_dual_unit_iso (X : Scheme.{u}) : Nonempty (Scheme.Modules.dual (𝟙_ X.Modules) ≅ 𝟙_ _) := by
  obtain ⟨-, ⟨d⟩⟩ := (Scheme.Modules.isInvertible_unit X).dual_monoidalV2
  exact ⟨(λ_ _).symm ≪≫ d⟩

def swapMiddle {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (W X Y Z : C) :
    (W ⊗ X) ⊗ (Y ⊗ Z) ≅ (W ⊗ Y) ⊗ (X ⊗ Z) :=
  α_ W X (Y ⊗ Z) ≪≫ whiskerLeftIso W ((α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z) ≪≫
    (α_ W Y (X ⊗ Z)).symm

theorem locIsoOnBase_of_tensor_dual_dual_unit {R : Type u} [CommRing R] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of R)) {M X Y : Z.Modules}
    (hX : Scheme.Modules.IsInvertible X) (hY : Scheme.Modules.IsInvertible Y)
    (h : LocIsoOnBase g (M ⊗ (Scheme.Modules.dual X ⊗ Scheme.Modules.dual Y)) (𝟙_ _)) :
    LocIsoOnBase g M (X ⊗ Y) := by
  obtain ⟨dX⟩ := nonempty_dual_tensor_iso_unit hX
  obtain ⟨dY⟩ := nonempty_dual_tensor_iso_unit hY
  have h1 : LocIsoOnBase g ((M ⊗ (Scheme.Modules.dual X ⊗ Scheme.Modules.dual Y)) ⊗ (X ⊗ Y)) (X ⊗ Y) :=
    (LocIsoOnBase.equivalence _).trans (LocIsoOnBase.tensor h ((LocIsoOnBase.equivalence _).refl (X ⊗ Y)))
      (locIsoOnBase_of_iso g (λ_ _))
  let I : (M ⊗ (Scheme.Modules.dual X ⊗ Scheme.Modules.dual Y)) ⊗ (X ⊗ Y) ≅ M :=
    α_ _ _ _ ≪≫ whiskerLeftIso M (swapMiddle _ _ _ _ ≪≫ (dX ⊗ᵢ dY) ≪≫ λ_ _) ≪≫ ρ_ M
  exact (LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso g I.symm) h1

section Geometry

variable (hA : AbelianSchemePropertyBundle S f)
include hA

theorem isProper : IsProper f := hA.proper

theorem flat : Flat f := by
  have := hA.smooth
  infer_instance

private theorem _root_.GoodReductionJacobian.KRepNoethAux.geometricallyIntegral : GeometricallyIntegral f := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have hZ : AbelianSchemePropertyBundle K snd := hA.of_isPullback h
  have : GeometricallyIntegral snd := hZ.geometricallyIntegral
  exact GeometricallyIntegral.isIntegral_of_subsingleton snd

p2m_export "GoodReductionJacobian.KRepNoethAux" "geometricallyIntegral"
theorem geometricallyConnected : GeometricallyConnected f := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : IsIntegral Z := (geometricallyIntegral hA).1 y fst snd h
  infer_instance

theorem geometricallyReduced : GeometricallyReduced f := by
  have := geometricallyIntegral hA
  infer_instance

theorem bijective_appTop_baseChange (B : Type u) [CommRing B] [Algebra S B] :
    Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S B)))).appTop := by
  have := isProper hA
  have := flat hA
  have := hA.smooth
  have := geometricallyConnected hA
  have := geometricallyReduced hA
  exact AlgebraicGeometry.bijective_app_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S B)))) ⊤

end Geometry

section Slice

variable (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f)

theorem sliceAt_fst : sliceAt f x ≫ pullback.fst f f = pullback.fst f t := pullback.lift_fst _ _ _

theorem sliceAt_snd : sliceAt f x ≫ pullback.snd f f = pullback.snd f t ≫ x.1 := pullback.lift_snd _ _ _

theorem sliceAt_addMor : sliceAt f x ≫ addMor f L = L.mulRight t x := by
  have hψ : sliceAt f x ≫ (pullback.fst f f ≫ f) = pullback.snd f t ≫ t := by
    rw [← Category.assoc, sliceAt_fst, pullback.condition]
  have h := congrArg Subtype.val
    (L.mul_natural (pullback.fst f f ≫ f) (pullback.snd f t ≫ t) (sliceAt f x) hψ
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
  simp only [schemeHomOverComp_coe] at h
  change sliceAt f x ≫ addMor f L = _ at h
  rw [h]
  unfold RelativeGroupLaw.mulRight
  refine mul_val_congr L rfl _ _ _ _ ?_ ?_
  · simp [schemeHomOverComp, sliceAt_fst, RelativeGroupLaw.fstPoint]
  · simp [schemeHomOverComp, sliceAt_snd, RelativeGroupLaw.sndPoint]

theorem nonempty_sliceAt_mumfordBundle_iso (𝓛 : A.Modules) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback (L.mulRight t x)).obj 𝓛 ⊗
        ((Scheme.Modules.pullback (pullback.fst f t)).obj (Scheme.Modules.dual 𝓛) ⊗
          (Scheme.Modules.pullback (pullback.snd f t ≫ x.1)).obj (Scheme.Modules.dual 𝓛))) := by
  refine ⟨?_⟩
  refine Scheme.Modules.pullbackTensorObjIso (sliceAt f x) _ _ ≪≫ ?_
  refine (?_ ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso (sliceAt f x) _ _ ≪≫ (?_ ⊗ᵢ ?_)))
  · exact (Scheme.Modules.pullbackComp (sliceAt f x) (addMor f L)).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (sliceAt_addMor L x)).app 𝓛
  · exact (Scheme.Modules.pullbackComp (sliceAt f x) (pullback.fst f f)).app _ ≪≫
      (Scheme.Modules.pullbackCongr (sliceAt_fst x)).app _
  · exact (Scheme.Modules.pullbackComp (sliceAt f x) (pullback.snd f f)).app _ ≪≫
      (Scheme.Modules.pullbackCongr (sliceAt_snd x)).app _

end Slice

section AutomorphicFormDictionary

variable (L : RelativeGroupLaw S f) {𝓛 : A.Modules} (hinv : Scheme.Modules.IsInvertible 𝓛)
  {R : Type u} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f)
include hinv

theorem isInStabilizer_iff_locIsoOnBase :
    L.IsInStabilizer 𝓛 t x ↔
      LocIsoOnBase (pullback.snd f t)
        ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ ((pullback f t).Modules)) := by

  set g : pullback f t ⟶ Spec (CommRingCat.of R) := pullback.snd f t with hg
  set P : (pullback f t).Modules := (Scheme.Modules.pullback (L.mulRight t x)).obj 𝓛 with hP
  set Q : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛 with hQ
  set Q' : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.fst f t)).obj (Scheme.Modules.dual 𝓛) with hQ'
  set Y' : (pullback f t).Modules :=
    (Scheme.Modules.pullback (pullback.snd f t ≫ x.1)).obj (Scheme.Modules.dual 𝓛) with hY'
  have hQinv : Scheme.Modules.IsInvertible Q := hinv.pullback _

  obtain ⟨eQ'⟩ : Nonempty (Q' ≅ Scheme.Modules.dual Q) := hinv.pullback_dual_monoidalV2 (pullback.fst f t)

  have hY'triv : LocIsoOnBase g Y' (𝟙_ _) := by
    have hb : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback x.1).obj (Scheme.Modules.dual 𝓛)) :=
      hinv.dual_monoidalV2.1.pullback _
    have h0 := locIsoOnBase_pullback_of_isInvertible_base g hb
    exact (LocIsoOnBase.equivalence _).trans
      (locIsoOnBase_of_iso g ((Scheme.Modules.pullbackComp (pullback.snd f t) x.1).app _).symm) h0

  obtain ⟨eΛ⟩ := nonempty_sliceAt_mumfordBundle_iso L x 𝓛

  have hdef : L.IsInStabilizer 𝓛 t x ↔ LocIsoOnBase g P Q := Iff.rfl
  rw [hdef]
  constructor
  ·
    intro h
    obtain ⟨dQ⟩ := nonempty_tensor_dual_iso_unit hQinv
    have h1 : LocIsoOnBase g (Q' ⊗ Y') (Scheme.Modules.dual Q ⊗ 𝟙_ _) :=
      LocIsoOnBase.tensor (locIsoOnBase_of_iso g eQ') hY'triv
    have h2 : LocIsoOnBase g (P ⊗ (Q' ⊗ Y')) (Q ⊗ (Scheme.Modules.dual Q ⊗ 𝟙_ _)) := LocIsoOnBase.tensor h h1
    have I : Q ⊗ (Scheme.Modules.dual Q ⊗ 𝟙_ _) ≅ 𝟙_ _ := (α_ _ _ _).symm ≪≫ (dQ ⊗ᵢ Iso.refl _) ≪≫ λ_ _
    exact (LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso g eΛ)
      ((LocIsoOnBase.equivalence _).trans h2 (locIsoOnBase_of_iso g I))
  ·
    intro h
    obtain ⟨du⟩ := nonempty_dual_unit_iso (pullback f t)
    have h1 : LocIsoOnBase g (Scheme.Modules.dual Q ⊗ Scheme.Modules.dual (𝟙_ _)) (Q' ⊗ Y') :=
      LocIsoOnBase.tensor (locIsoOnBase_of_iso g eQ'.symm)
        ((LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso g du) ((LocIsoOnBase.equivalence _).symm hY'triv))
    have h2 : LocIsoOnBase g (P ⊗ (Scheme.Modules.dual Q ⊗ Scheme.Modules.dual (𝟙_ _))) (P ⊗ (Q' ⊗ Y')) :=
      LocIsoOnBase.tensor ((LocIsoOnBase.equivalence _).refl P) h1
    have h3 : LocIsoOnBase g (P ⊗ (Scheme.Modules.dual Q ⊗ Scheme.Modules.dual (𝟙_ _))) (𝟙_ _) :=
      (LocIsoOnBase.equivalence _).trans h2
        ((LocIsoOnBase.equivalence _).trans ((LocIsoOnBase.equivalence _).symm (locIsoOnBase_of_iso g eΛ)) h)
    have h4 : LocIsoOnBase g P (Q ⊗ 𝟙_ _) :=
      locIsoOnBase_of_tensor_dual_dual_unit g hQinv (Scheme.Modules.isInvertible_unit _) h3
    exact (LocIsoOnBase.equivalence _).trans h4 (locIsoOnBase_of_iso g (ρ_ Q))

end AutomorphicFormDictionary

end GoodReductionJacobian.KRepNoethAux

end

open GoodReductionJacobian.KRepNoethAux in
theorem solution
    {S : Type u} [CommRing S] [IsNoetherianRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (K : Scheme.{u}) (ι : K ⟶ A), IsClosedImmersion ι ∧
      ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f),
        (∃ k : Spec (CommRingCat.of R) ⟶ K, k ≫ ι = x.1) ↔
          LocIsoOnBase (pullback.snd f t)
            ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ ((pullback f t).Modules)) := by
  have : IsProper f := isProper hA
  have : Flat f := flat hA
  have : GeometricallyIntegral f := geometricallyIntegral hA
  have hH0 : ∀ (B : Type u) [CommRing B] [Algebra S B],
      Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap S B)))).appTop :=
    fun B _ _ => bijective_appTop_baseChange hA B
  obtain ⟨K, ι, hcl, hK⟩ := L.exists_isClosedImmersion_forall_iff_isInStabilizer hH0 𝓛 hinv
  refine ⟨K, ι, hcl, fun R _ t x => (hK t x).trans ?_⟩
  exact isInStabilizer_iff_locIsoOnBase L hinv x
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing
    {S : Type u} [CommRing S] [IsNoetherianRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (hA : AbelianSchemePropertyBundle S f) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (K : Scheme.{u}) (ι : K ⟶ A), IsClosedImmersion ι ∧
      ∀ (R : Type u) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f),
        (∃ k : Spec (CommRingCat.of R) ⟶ K, k ≫ ι = x.1) ↔
          LocIsoOnBase (pullback.snd f t)
            ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ ((pullback f t).Modules)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing.solution
end
