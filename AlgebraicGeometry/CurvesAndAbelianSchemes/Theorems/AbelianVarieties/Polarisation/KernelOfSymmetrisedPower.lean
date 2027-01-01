import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceMultiplicativeCommRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceAtIdentityTrivialCommRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace MumfordSliceTensorShuffle

p2m_open "CategoryTheory.MonoidalCategory"

variable {C : Type*} [Category C] [MonoidalCategory C]

noncomputable def swapMiddle [BraidedCategory C] (W X Y Z : C) : (W ⊗ X) ⊗ (Y ⊗ Z) ≅ (W ⊗ Y) ⊗ (X ⊗ Z) :=
  α_ W X (Y ⊗ Z) ≪≫ whiskerLeftIso W ((α_ X Y Z).symm ≪≫ whiskerRightIso (β_ X Y) Z ≪≫ α_ Y X Z) ≪≫
    (α_ W Y (X ⊗ Z)).symm

noncomputable def shuffle6 [BraidedCategory C] (a a' b b' c c' : C) :
    (a ⊗ a') ⊗ ((b ⊗ b') ⊗ (c ⊗ c')) ≅ (a ⊗ (b ⊗ c)) ⊗ (a' ⊗ (b' ⊗ c')) :=
  whiskerLeftIso (a ⊗ a') (swapMiddle b b' c c') ≪≫ swapMiddle a a' (b ⊗ c) (b' ⊗ c')

noncomputable def isoOfTensorIsoUnit [BraidedCategory C] {A B D : C} (eB : A ⊗ B ≅ 𝟙_ C) (eD : A ⊗ D ≅ 𝟙_ C) : B ≅ D :=
  (λ_ B).symm ≪≫ whiskerRightIso ((β_ D A ≪≫ eD).symm) B ≪≫ α_ D A B ≪≫ whiskerLeftIso D eB ≪≫ ρ_ D

end MumfordSliceTensorShuffle

theorem solution
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (𝓛 𝓛' : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛' : Scheme.Modules.IsInvertible 𝓛')
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L (𝓛 ⊗ 𝓛')) ≅ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛')) := by
  classical

  obtain ⟨hd, ⟨e₁⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛
  obtain ⟨hd', ⟨e₂⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛'
  obtain ⟨-, ⟨e₁₂⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 (Scheme.Modules.IsInvertible.tensor_monoidalV2 h𝓛 h𝓛')

  let eD : (𝓛 ⊗ 𝓛') ⊗ (Scheme.Modules.dual 𝓛 ⊗ Scheme.Modules.dual 𝓛') ≅ 𝟙_ A.Modules :=
    MumfordSliceTensorShuffle.swapMiddle 𝓛 𝓛' (Scheme.Modules.dual 𝓛) (Scheme.Modules.dual 𝓛') ≪≫ (e₁ ⊗ᵢ e₂) ≪≫ λ_ (𝟙_ A.Modules)
  let dT : Scheme.Modules.dual (𝓛 ⊗ 𝓛') ≅ Scheme.Modules.dual 𝓛 ⊗ Scheme.Modules.dual 𝓛' :=
    MumfordSliceTensorShuffle.isoOfTensorIsoUnit e₁₂ eD

  let μ := addMor f L
  let p₁ := pullback.fst f f
  let p₂ := pullback.snd f f
  let eΛ : mumfordBundle f L (𝓛 ⊗ 𝓛') ≅ mumfordBundle f L 𝓛 ⊗ mumfordBundle f L 𝓛' :=
    (Scheme.Modules.pullbackTensorObjIso μ 𝓛 𝓛' ⊗ᵢ
      (((Scheme.Modules.pullback p₁).mapIso dT ≪≫ Scheme.Modules.pullbackTensorObjIso p₁ _ _) ⊗ᵢ
        ((Scheme.Modules.pullback p₂).mapIso dT ≪≫ Scheme.Modules.pullbackTensorObjIso p₂ _ _))) ≪≫
      MumfordSliceTensorShuffle.shuffle6 _ _ _ _ _ _
  exact ⟨(Scheme.Modules.pullback (sliceAt f x)).mapIso eΛ ≪≫ Scheme.Modules.pullbackTensorObjIso (sliceAt f x) _ _⟩
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (𝓛 𝓛' : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛' : Scheme.Modules.IsInvertible 𝓛')
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L (𝓛 ⊗ 𝓛')) ≅ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛')) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_pullback_negMor_iso_of_commRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace MumfordSliceNegPullback

theorem inv_natural {R₀ : Type} [CommRing R₀] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R₀)}
    (G : RelativeGroupLaw R₀ f) {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R₀)) (t' : T' ⟶ Spec (CommRingCat.of R₀))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  let := G.pointGroup t'
  have h : GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) * GoodReductionJacobian.schemeHomOverComp ψ hψ x = 1 := by
    show G.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x)) (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = G.one t'
    rw [← G.mul_natural t t' ψ hψ, G.inv_mul_cancel, G.one_natural t t' ψ hψ]
  show GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) = (GoodReductionJacobian.schemeHomOverComp ψ hψ x)⁻¹
  exact (inv_eq_of_mul_eq_one_left h).symm

end MumfordSliceNegPullback

theorem solution
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L ((Scheme.Modules.pullback (negMor f L)).obj 𝓛)) ≅
      (Scheme.Modules.pullback
        (pullback.lift (pullback.fst f t ≫ negMor f L) (pullback.snd f t)
          (by rw [Category.assoc, negMor_over]; exact pullback.condition))).obj ((Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛))) := by

  let N := negMor f L
  let P := pullback f t
  let fst' : P ⟶ A := pullback.fst f t
  let snd' := pullback.snd f t
  let p₁ := pullback.fst f f
  let p₂ := pullback.snd f f
  let μ := addMor f L
  let σ : P ⟶ pullback f f := sliceAt f x
  let σ' : P ⟶ pullback f f := sliceAt f (L.inv t x)
  have hN : N ≫ f = f := negMor_over f L
  let N' : P ⟶ P := pullback.lift (fst' ≫ N) snd' (by rw [Category.assoc, negMor_over]; exact pullback.condition)
  have hNNc : (p₁ ≫ N) ≫ f = (p₂ ≫ N) ≫ f := by
    rw [Category.assoc, Category.assoc, hN]; exact pullback.condition
  let NN : pullback f f ⟶ pullback f f := pullback.lift (p₁ ≫ N) (p₂ ≫ N) hNNc
  have hNN₁ : NN ≫ p₁ = p₁ ≫ N := pullback.lift_fst _ _ _
  have hNN₂ : NN ≫ p₂ = p₂ ≫ N := pullback.lift_snd _ _ _

  have hinv : ∀ {T₀ : Scheme.{0}} (t₀ : T₀ ⟶ Spec (CommRingCat.of S)) (y : SchemeHomOver t₀ f), (L.inv t₀ y).1 = y.1 ≫ N := by
    intro T₀ t₀ y
    have hy : y = GoodReductionJacobian.schemeHomOverComp y.1 y.2 (idPt f) := by
      apply Subtype.ext; show y.1 = y.1 ≫ 𝟙 A; rw [Category.comp_id]
    conv_lhs => rw [hy, ← MumfordSliceNegPullback.inv_natural L f t₀ y.1 y.2 (idPt f)]
    rfl

  have hμ : μ ≫ f = p₁ ≫ f := addMor_over f L
  have hNNf : NN ≫ (p₁ ≫ f) = p₁ ≫ f := by rw [← Category.assoc, hNN₁, Category.assoc, hN]
  let P₁ : SchemeHomOver (p₁ ≫ f) f := ⟨p₁, rfl⟩
  let P₂ : SchemeHomOver (p₁ ≫ f) f := ⟨p₂, pullback.condition.symm⟩
  have hcomp₁ : GoodReductionJacobian.schemeHomOverComp NN hNNf P₁ = L.inv _ P₁ := by
    apply Subtype.ext
    show NN ≫ p₁ = (L.inv _ P₁).1
    rw [hinv, hNN₁]
  have hcomp₂ : GoodReductionJacobian.schemeHomOverComp NN hNNf P₂ = L.inv _ P₂ := by
    apply Subtype.ext
    show NN ≫ p₂ = (L.inv _ P₂).1
    rw [hinv, hNN₂]
  have hE1 : NN ≫ μ = μ ≫ N := by

    have h1 := L.mul_natural (p₁ ≫ f) (p₁ ≫ f) NN hNNf P₁ P₂
    rw [hcomp₁, hcomp₂] at h1

    have hμpt : GoodReductionJacobian.schemeHomOverComp μ hμ (idPt f) = L.mul (p₁ ≫ f) P₁ P₂ := by
      apply Subtype.ext; show μ ≫ 𝟙 A = μ; rw [Category.comp_id]
    have h2 := MumfordSliceNegPullback.inv_natural L f (p₁ ≫ f) μ hμ (idPt f)
    rw [hμpt] at h2

    let := L.pointGroup (p₁ ≫ f)
    have hgrp : L.inv (p₁ ≫ f) (L.mul (p₁ ≫ f) P₁ P₂) = L.mul (p₁ ≫ f) (L.inv _ P₁) (L.inv _ P₂) := by
      show (P₁ * P₂)⁻¹ = P₁⁻¹ * P₂⁻¹
      rw [mul_inv_rev]
      exact hc _ _ _
    have h3 : (GoodReductionJacobian.schemeHomOverComp NN hNNf (L.mul (p₁ ≫ f) P₁ P₂)).1 =
        (GoodReductionJacobian.schemeHomOverComp μ hμ (L.inv f (idPt f))).1 := by
      rw [h1, h2, hgrp]
    exact h3

  have hσ₁ : σ ≫ p₁ = fst' := pullback.lift_fst _ _ _
  have hσ₂ : σ ≫ p₂ = snd' ≫ x.1 := pullback.lift_snd _ _ _
  have hσ'₁ : σ' ≫ p₁ = fst' := pullback.lift_fst _ _ _
  have hσ'₂ : σ' ≫ p₂ = snd' ≫ (L.inv t x).1 := pullback.lift_snd _ _ _
  have hN'₁ : N' ≫ fst' = fst' ≫ N := pullback.lift_fst _ _ _
  have hN'₂ : N' ≫ snd' = snd' := pullback.lift_snd _ _ _
  have hE3 : σ ≫ NN = N' ≫ σ' := by
    apply pullback.hom_ext
    · show (σ ≫ NN) ≫ p₁ = (N' ≫ σ') ≫ p₁
      rw [Category.assoc, hNN₁, ← Category.assoc, hσ₁, Category.assoc, hσ'₁, hN'₁]
    · show (σ ≫ NN) ≫ p₂ = (N' ≫ σ') ≫ p₂
      rw [Category.assoc N' σ' p₂, hσ'₂, ← Category.assoc N' snd' _, hN'₂, hinv t x, Category.assoc σ NN p₂, hNN₂,
        ← Category.assoc σ p₂ N, hσ₂, Category.assoc]

  obtain ⟨epd⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 N h𝓛
  let ea : (Scheme.Modules.pullback μ).obj ((Scheme.Modules.pullback N).obj 𝓛) ≅
      (Scheme.Modules.pullback NN).obj ((Scheme.Modules.pullback μ).obj 𝓛) :=
    (Scheme.Modules.pullbackComp μ N).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hE1.symm).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp NN μ).app 𝓛).symm
  let eb : (Scheme.Modules.pullback p₁).obj (Scheme.Modules.dual ((Scheme.Modules.pullback N).obj 𝓛)) ≅
      (Scheme.Modules.pullback NN).obj ((Scheme.Modules.pullback p₁).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullback p₁).mapIso epd.symm ≪≫ (Scheme.Modules.pullbackComp p₁ N).app _ ≪≫
      (Scheme.Modules.pullbackCongr hNN₁.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp NN p₁).app _).symm
  let ec : (Scheme.Modules.pullback p₂).obj (Scheme.Modules.dual ((Scheme.Modules.pullback N).obj 𝓛)) ≅
      (Scheme.Modules.pullback NN).obj ((Scheme.Modules.pullback p₂).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullback p₂).mapIso epd.symm ≪≫ (Scheme.Modules.pullbackComp p₂ N).app _ ≪≫
      (Scheme.Modules.pullbackCongr hNN₂.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp NN p₂).app _).symm
  let eΛ : mumfordBundle f L ((Scheme.Modules.pullback N).obj 𝓛) ≅ (Scheme.Modules.pullback NN).obj (mumfordBundle f L 𝓛) :=
    (ea ⊗ᵢ ((eb ⊗ᵢ ec) ≪≫ (Scheme.Modules.pullbackTensorObjIso NN _ _).symm)) ≪≫
      (Scheme.Modules.pullbackTensorObjIso NN _ _).symm

  exact ⟨(Scheme.Modules.pullback σ).mapIso eΛ ≪≫ (Scheme.Modules.pullbackComp σ NN).app _ ≪≫
    (Scheme.Modules.pullbackCongr hE3).app _ ≪≫ ((Scheme.Modules.pullbackComp N' σ').app _).symm⟩
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_pullback_negMor_iso_of_commRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_mumfordBundle_pullback_negMor_iso_of_commRing
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L ((Scheme.Modules.pullback (negMor f L)).obj 𝓛)) ≅
      (Scheme.Modules.pullback
        (pullback.lift (pullback.fst f t ≫ negMor f L) (pullback.snd f t)
          (by rw [Category.assoc, negMor_over]; exact pullback.condition))).obj ((Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_pullback_negMor_iso_of_commRing.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_pullback_negMor_prod_sliceAt_mumfordBundle_dual_of_commRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped CategoryTheory.MonObj

noncomputable section

namespace MumfordSliceNegDual

section Mon

variable {X : Scheme.{0}}

def cancelL {M M' : X.Modules} (ε : M ⊗ M' ≅ 𝟙_ X.Modules) (N : X.Modules) : M ⊗ (M' ⊗ N) ≅ N :=
  (α_ M M' N).symm ≪≫ (ε ⊗ᵢ Iso.refl N) ≪≫ λ_ N

def middleSwap (M N P Q : X.Modules) : (M ⊗ N) ⊗ (P ⊗ Q) ≅ (M ⊗ P) ⊗ (N ⊗ Q) :=
  α_ M N (P ⊗ Q) ≪≫ whiskerLeftIso M ((α_ N P Q).symm ≪≫ (β_ N P ⊗ᵢ Iso.refl Q) ≪≫ α_ P N Q) ≪≫
    (α_ M P (N ⊗ Q)).symm

def rearrange (Mm U Mp V E : X.Modules) :
    ((Mm ⊗ U) ⊗ (Mp ⊗ V)) ⊗ E ≅ (Mp ⊗ (E ⊗ Mm)) ⊗ (U ⊗ V) :=
  (middleSwap Mm U Mp V ⊗ᵢ Iso.refl E) ≪≫ β_ _ E ≪≫ (α_ E (Mm ⊗ Mp) (U ⊗ V)).symm ≪≫
    (((α_ E Mm Mp).symm ≪≫ β_ (E ⊗ Mm) Mp) ⊗ᵢ Iso.refl (U ⊗ V))

end Mon

section GroupLawBits

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)

theorem comp_addMor {T : Scheme.{0}} {t' : T ⟶ Spec (CommRingCat.of S)} (ψ : T ⟶ pullback f f)
    (hψ : ψ ≫ (pullback.fst f f ≫ f) = t') (P Q : SchemeHomOver t' f)
    (hP : ψ ≫ pullback.fst f f = P.1) (hQ : ψ ≫ pullback.snd f f = Q.1) :
    ψ ≫ addMor f L = (L.mul t' P Q).1 := by
  have nat := L.mul_natural (pullback.fst f f ≫ f) t' ψ hψ
    ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
  have h1 : schemeHomOverComp ψ hψ ⟨pullback.fst f f, rfl⟩ = P := Subtype.ext hP
  have h2 : schemeHomOverComp ψ hψ ⟨pullback.snd f f, pullback.condition.symm⟩ = Q := Subtype.ext hQ
  rw [h1, h2] at nat
  have h3 := congrArg Subtype.val nat
  simpa [schemeHomOverComp, addMor] using h3

theorem inv_comp {T T' : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (t' : T' ⟶ Spec (CommRingCat.of S))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (L.inv t x) = L.inv t' (schemeHomOverComp ψ hψ x) := by
  let := L.pointGroup t
  let := L.pointGroup t'
  exact map_inv (MonoidHom.mk' (schemeHomOverComp ψ hψ) (L.mul_natural t t' ψ hψ)) x

variable (𝓛 : A.Modules)

def pullbackMumfordIso {T : Scheme.{0}} (ψ : T ⟶ pullback f f) (g₁ g₂ g₃ : T ⟶ A)
    (h₁ : ψ ≫ addMor f L = g₁) (h₂ : ψ ≫ pullback.fst f f = g₂) (h₃ : ψ ≫ pullback.snd f f = g₃) :
    (Scheme.Modules.pullback ψ).obj (mumfordBundle f L 𝓛) ≅
      (Scheme.Modules.pullback g₁).obj 𝓛 ⊗
        ((Scheme.Modules.pullback g₂).obj (Scheme.Modules.dual 𝓛) ⊗
          (Scheme.Modules.pullback g₃).obj (Scheme.Modules.dual 𝓛)) := by
  unfold mumfordBundle
  exact Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    (((Scheme.Modules.pullbackComp ψ _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr h₁).app 𝓛) ⊗ᵢ
      (Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
        (((Scheme.Modules.pullbackComp ψ _).app _ ≪≫ (Scheme.Modules.pullbackCongr h₂).app _) ⊗ᵢ
          ((Scheme.Modules.pullbackComp ψ _).app _ ≪≫ (Scheme.Modules.pullbackCongr h₃).app _))))

def pairIso {T : Scheme.{0}} (g : T ⟶ A) (e𝓛 : 𝓛 ⊗ Scheme.Modules.dual 𝓛 ≅ 𝟙_ A.Modules) :
    (Scheme.Modules.pullback g).obj 𝓛 ⊗ (Scheme.Modules.pullback g).obj (Scheme.Modules.dual 𝓛) ≅ 𝟙_ T.Modules :=
  (Scheme.Modules.pullbackTensorObjIso g _ _).symm ≪≫ (Scheme.Modules.pullback g).mapIso e𝓛 ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso g

end GroupLawBits

theorem main
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f)
    (n : pullback f t ⟶ pullback f t) (hn₁ : n ≫ pullback.fst f t = pullback.fst f t ≫ negMor f L)
    (hn₂ : n ≫ pullback.snd f t = pullback.snd f t) :
    LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback n).obj ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)))
      (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛))) := by

  have Q := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  have ofIso : ∀ {M M' : (pullback f t).Modules}, (M ≅ M') → LocIsoOnBase (pullback.snd f t) M M' :=
    fun e _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩
  have hdual := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛
  obtain ⟨e𝓛⟩ := hdual.2

  let tT : pullback f t ⟶ Spec (CommRingCat.of S) := pullback.snd f t ≫ t
  let a : SchemeHomOver tT f := L.fstPoint t
  let b : SchemeHomOver tT f := L.sndPoint t x
  let c : SchemeHomOver tT f := L.inv tT a
  have hp₁f : pullback.fst f t ≫ f = tT := pullback.condition
  have hcval : c.1 = pullback.fst f t ≫ negMor f L := by
    have h := inv_comp f L f tT (pullback.fst f t) hp₁f (idPt f)
    have hid : schemeHomOverComp (pullback.fst f t) hp₁f (idPt f) = a :=
      Subtype.ext (by simp [schemeHomOverComp, idPt, a])
    rw [hid] at h
    have h' := congrArg Subtype.val h
    simpa [schemeHomOverComp, negMor] using h'.symm
  have heval : (L.one tT).1 = pullback.snd f t ≫ (L.one t).1 := by
    have h := congrArg Subtype.val (L.sndPoint_one t)
    simpa using h.symm

  have hg_abc : L.mul tT (L.mul tT a b) c = b := by
    let := L.pointGroup tT
    show a * b * a⁻¹ = b
    rw [show a * b = b * a from hc tT a b]
    exact mul_inv_cancel_right b a
  have hg_ac : L.mul tT a c = L.one tT := L.mul_inv_cancel tT a
  have hg_bc : L.mul tT b c = L.mul tT c b := hc tT b c

  have hp1 : sliceAt f x ≫ pullback.fst f f = pullback.fst f t := by unfold sliceAt; exact pullback.lift_fst _ _ _
  have hp2 : sliceAt f x ≫ pullback.snd f f = pullback.snd f t ≫ x.1 := by unfold sliceAt; exact pullback.lift_snd _ _ _
  have hψ : sliceAt f x ≫ (pullback.fst f f ≫ f) = tT := by rw [← Category.assoc, hp1]; exact hp₁f
  have key : sliceAt f x ≫ addMor f L = (L.mul tT a b).1 := comp_addMor f L _ hψ a b hp1 hp2
  have hn1 : (n ≫ sliceAt f x) ≫ pullback.fst f f = pullback.fst f t ≫ negMor f L := by
    rw [Category.assoc, hp1, hn₁]
  have hn2 : (n ≫ sliceAt f x) ≫ pullback.snd f f = pullback.snd f t ≫ x.1 := by
    rw [Category.assoc, hp2, ← Category.assoc, hn₂]
  have hψn : (n ≫ sliceAt f x) ≫ (pullback.fst f f ≫ f) = tT := by
    rw [← Category.assoc, hn1, Category.assoc, negMor_over]; exact hp₁f
  have keyn : (n ≫ sliceAt f x) ≫ addMor f L = (L.mul tT c b).1 :=
    comp_addMor f L _ hψn c b (hn1.trans hcval.symm) hn2

  let La : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛
  let Lb : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.snd f t ≫ x.1)).obj 𝓛
  let Lc : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.fst f t ≫ negMor f L)).obj 𝓛
  let Da : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.fst f t)).obj (Scheme.Modules.dual 𝓛)
  let Db : (pullback f t).Modules := (Scheme.Modules.pullback (pullback.snd f t ≫ x.1)).obj (Scheme.Modules.dual 𝓛)
  let Dc : (pullback f t).Modules :=
    (Scheme.Modules.pullback (pullback.fst f t ≫ negMor f L)).obj (Scheme.Modules.dual 𝓛)
  let Sp : (pullback f t).Modules := (Scheme.Modules.pullback (L.mul tT a b).1).obj 𝓛
  let Sm : (pullback f t).Modules := (Scheme.Modules.pullback (L.mul tT c b).1).obj 𝓛
  let E : (pullback f t).Modules := (Scheme.Modules.pullback (L.one tT).1).obj 𝓛
  let W : (pullback f t).Modules := (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)
  let nW : (pullback f t).Modules := (Scheme.Modules.pullback n).obj W

  have E0 : W ≅ Sp ⊗ (Da ⊗ Db) := pullbackMumfordIso f L 𝓛 (sliceAt f x) _ _ _ key hp1 hp2
  have E0' : nW ≅ Sm ⊗ (Dc ⊗ Db) :=
    (Scheme.Modules.pullbackComp n (sliceAt f x)).app _ ≪≫
      pullbackMumfordIso f L 𝓛 (n ≫ sliceAt f x) _ _ _ keyn hn1 hn2

  have εa : La ⊗ Da ≅ 𝟙_ _ := pairIso 𝓛 _ e𝓛
  have εb : Lb ⊗ Db ≅ 𝟙_ _ := pairIso 𝓛 _ e𝓛
  have εc : Lc ⊗ Dc ≅ 𝟙_ _ := pairIso 𝓛 _ e𝓛

  let : GrpObj (Over.mk f) := L.grpObjOverMk
  have : IsCommMonObj (Over.mk f) := L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr (fun t x y => hc t x y)
  let a' : Over.mk tT ⟶ Over.mk f := schemeHomOverToOverHom a
  let b' : Over.mk tT ⟶ Over.mk f := schemeHomOverToOverHom b
  let c' : Over.mk tT ⟶ Over.mk f := schemeHomOverToOverHom c
  obtain ⟨CU0⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_mul_mul_tensor_iso_tensor_pullback_one_of_commRing
    f L hc hA 𝓛 h𝓛 (Y := Over.mk tT) a' b' c'

  let F : (pullback f t).Modules :=
    (Scheme.Modules.pullback (Over.mk tT).hom).obj ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛)
  have hmul : ∀ φ ψ : Over.mk tT ⟶ Over.mk f,
      (φ * ψ).left = (L.mul tT (overHomToSchemeHomOver φ) (overHomToSchemeHomOver ψ)).1 := fun φ ψ =>
    congrArg Subtype.val (L.overHomToSchemeHomOver_mul tT φ ψ)
  have hrt : ∀ p : SchemeHomOver tT f, overHomToSchemeHomOver (schemeHomOverToOverHom p) = p :=
    fun p => overHomToSchemeHomOver_schemeHomOverToOverHom p
  have h_ab : (a' * b').left = (L.mul tT a b).1 := by rw [hmul, hrt, hrt]
  have h_ac : (a' * c').left = (L.one tT).1 := by rw [hmul, hrt, hrt, hg_ac]
  have h_bc : (b' * c').left = (L.mul tT c b).1 := by rw [hmul, hrt, hrt, hg_bc]
  have h_abc : (a' * b' * c').left = b.1 := by
    rw [hmul, hrt, L.overHomToSchemeHomOver_mul tT, hrt, hrt, hg_abc]
  have ha' : a'.left = pullback.fst f t := rfl
  have hb' : b'.left = pullback.snd f t ≫ x.1 := rfl
  have hc' : c'.left = pullback.fst f t ≫ negMor f L := hcval
  have cg : ∀ {g g' : pullback f t ⟶ A}, g = g' →
      ((Scheme.Modules.pullback g).obj 𝓛 ≅ (Scheme.Modules.pullback g').obj 𝓛) :=
    fun h => (Scheme.Modules.pullbackCongr h).app 𝓛
  have CU : Lb ⊗ (La ⊗ (Lb ⊗ Lc)) ≅ Sp ⊗ ((E ⊗ F) ⊗ Sm) :=
    (cg h_abc ⊗ᵢ (cg ha' ⊗ᵢ (cg hb' ⊗ᵢ cg hc'))).symm ≪≫ CU0 ≪≫ (cg h_ab ⊗ᵢ (cg h_ac ⊗ᵢ (cg h_bc ⊗ᵢ Iso.refl F))) ≪≫
      whiskerLeftIso Sp (whiskerLeftIso E (β_ Sm F) ≪≫ (α_ E F Sm).symm)

  have PD : (Lb ⊗ (La ⊗ (Lb ⊗ Lc))) ⊗ (Dc ⊗ (Db ⊗ (Da ⊗ Db))) ≅ 𝟙_ _ :=
    α_ _ _ _ ≪≫
      whiskerLeftIso Lb
        (α_ _ _ _ ≪≫ whiskerLeftIso La (α_ _ _ _ ≪≫ whiskerLeftIso Lb (cancelL εc _) ≪≫ cancelL εb _) ≪≫
          cancelL εa _) ≪≫ εb
  have G : (nW ⊗ W) ⊗ (E ⊗ F) ≅ 𝟙_ _ :=
    ((E0' ⊗ᵢ E0) ⊗ᵢ Iso.refl (E ⊗ F)) ≪≫ rearrange Sm (Dc ⊗ Db) Sp (Da ⊗ Db) (E ⊗ F) ≪≫
      (CU.symm ⊗ᵢ α_ Dc Db (Da ⊗ Db)) ≪≫ PD

  have heinv : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (L.one t).1).obj 𝓛) :=
    Scheme.Modules.IsInvertible.pullback _ h𝓛
  have hE : LocIsoOnBase (pullback.snd f t) E (𝟙_ _) := by
    intro s
    obtain ⟨U, hsU, ⟨eU⟩⟩ := heinv.1 s
    refine ⟨U, hsU, ⟨?_⟩⟩
    have hfact : (pullback.snd f t ⁻¹ᵁ U).ι ≫ (L.one tT).1 = ((pullback.snd f t ∣_ U) ≫ U.ι) ≫ (L.one t).1 := by
      rw [heval, ← Category.assoc, ← morphismRestrict_ι]
    exact (Scheme.Modules.pullbackComp _ _).app _ ≪≫ (Scheme.Modules.pullbackCongr hfact).app _ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫ ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback (pullback.snd f t ∣_ U)).mapIso eU ≪≫
      Scheme.Modules.pullbackUnitIso _ ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso _).symm

  have heinv' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback t).obj
      ((Scheme.Modules.pullback (L.one (𝟙 (Spec (CommRingCat.of S)))).1).obj 𝓛)) := (h𝓛.pullback _).pullback _
  have hF : LocIsoOnBase (pullback.snd f t) F (𝟙_ _) := by
    intro s
    obtain ⟨U, hsU, ⟨eU⟩⟩ := heinv'.1 s
    refine ⟨U, hsU, ⟨?_⟩⟩
    have hfact : (pullback.snd f t ⁻¹ᵁ U).ι ≫ (Over.mk tT).hom = ((pullback.snd f t ∣_ U) ≫ U.ι) ≫ t := by
      rw [morphismRestrict_ι, Category.assoc]; rfl
    exact (Scheme.Modules.pullbackComp _ _).app _ ≪≫ (Scheme.Modules.pullbackCongr hfact).app _ ≪≫
      ((Scheme.Modules.pullbackComp ((pullback.snd f t ∣_ U) ≫ U.ι) t).app _).symm ≪≫
      ((Scheme.Modules.pullbackComp (pullback.snd f t ∣_ U) U.ι).app _).symm ≪≫
      (Scheme.Modules.pullback (pullback.snd f t ∣_ U)).mapIso eU ≪≫
      Scheme.Modules.pullbackUnitIso _ ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso _).symm
  have hEF : LocIsoOnBase (pullback.snd f t) (E ⊗ F) (𝟙_ _) :=
    Q.trans (LocIsoOnBase.tensor hE hF) (ofIso (λ_ _))

  have h1 : LocIsoOnBase (pullback.snd f t) (nW ⊗ W) (𝟙_ _) :=
    Q.trans (ofIso (ρ_ (nW ⊗ W)).symm) (Q.trans (LocIsoOnBase.tensor (Q.refl (nW ⊗ W)) (Q.symm hEF)) (ofIso G))

  have hWinv : Scheme.Modules.IsInvertible W := by
    change Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛))
    unfold mumfordBundle
    exact Scheme.Modules.IsInvertible.pullback _
      (Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ h𝓛)
        (Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ hdual.1)
          (Scheme.Modules.IsInvertible.pullback _ hdual.1)))
  obtain ⟨eW⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hWinv).2
  have h2 : LocIsoOnBase (pullback.snd f t) nW (Scheme.Modules.dual W) :=
    Q.trans (ofIso ((ρ_ nW).symm ≪≫ (Iso.refl nW ⊗ᵢ eW.symm) ≪≫ (α_ _ _ _).symm))
      (Q.trans (LocIsoOnBase.tensor h1 (Q.refl _)) (ofIso (λ_ _)))
  exact h2

end MumfordSliceNegDual

end

open MumfordSliceNegDual in

theorem solution
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f t ≫ negMor f L) (pullback.snd f t)
          (by rw [Category.assoc, negMor_over]; exact pullback.condition))).obj ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)))
      (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛))) :=
  main S f L hc hA 𝓛 h𝓛 R t x _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
end S_AlgebraicGeometry_Polarisation_locIsoOnBase_pullback_negMor_prod_sliceAt_mumfordBundle_dual_of_commRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.locIsoOnBase_pullback_negMor_prod_sliceAt_mumfordBundle_dual_of_commRing
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback
        (pullback.lift (pullback.fst f t ≫ negMor f L) (pullback.snd f t)
          (by rw [Category.assoc, negMor_over]; exact pullback.condition))).obj ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)))
      (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_pullback_negMor_prod_sliceAt_mumfordBundle_dual_of_commRing.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_sliceAt_mumfordBundle_inv_dual_of_commRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛)) (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛))) := by
  have Q := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  have ofIso : ∀ {M M' : (pullback f t).Modules}, (M ≅ M') → LocIsoOnBase (pullback.snd f t) M M' :=
    fun e _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

  have g1 : LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f (L.one t))).obj (mumfordBundle f L 𝓛))
      ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛)) := by
    have h := locIsoOnBase_sliceAt_mumfordBundle_mul_tensor_of_commRing S f L hc hA 𝓛 h𝓛 R t x (L.inv t x)
    rwa [L.mul_inv_cancel t x] at h
  have h1 : LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛)) (𝟙_ _) :=
    Q.trans (Q.symm g1) (locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit_of_commRing f L 𝓛 h𝓛 R t)

  have hdual := (Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛).1
  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) := by
    unfold mumfordBundle
    exact Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ h𝓛)
      (Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ hdual)
        (Scheme.Modules.IsInvertible.pullback _ hdual))
  have hSx : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) := Scheme.Modules.IsInvertible.pullback _ hΛ
  obtain ⟨eS⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hSx).2

  have eDS : Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) ⊗ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ≅ 𝟙_ _ := (β_ _ _) ≪≫ eS

  have e3 : (Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛) ≅
      Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) ⊗ ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛)) :=
    (λ_ _).symm ≪≫ (eDS.symm ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _
  have h4 : LocIsoOnBase (pullback.snd f t)
      (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) ⊗ ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛)))
      (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) ⊗ 𝟙_ _) :=
    LocIsoOnBase.tensor (Q.refl _) h1
  exact Q.trans (ofIso e3) (Q.trans h4 (ofIso (ρ_ _)))
end S_AlgebraicGeometry_Polarisation_locIsoOnBase_sliceAt_mumfordBundle_inv_dual_of_commRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.locIsoOnBase_sliceAt_mumfordBundle_inv_dual_of_commRing
    (S : Type) [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f (L.inv t x))).obj (mumfordBundle f L 𝓛)) (Scheme.Modules.dual ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_locIsoOnBase_sliceAt_mumfordBundle_inv_dual_of_commRing.solution
end
namespace FermatProofs.SymmetrisedPowerKernel


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace KerRoot

section
variable {C : Type*} [Category C] [MonoidalCategory C]

noncomputable def isoOfTensorIsoUnit [BraidedCategory C] {A B D : C} (eB : A ⊗ B ≅ 𝟙_ C) (eD : A ⊗ D ≅ 𝟙_ C) : B ≅ D :=
  (λ_ B).symm ≪≫ whiskerRightIso ((β_ D A ≪≫ eD).symm) B ≪≫ α_ D A B ≪≫ whiskerLeftIso D eB ≪≫ ρ_ D

def mpow (M : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => mpow M n ⊗ M

noncomputable def monoidalPowAddIso (M : C) (a : ℕ) : ∀ b : ℕ, mpow M a ⊗ mpow M b ≅ mpow M (a + b)
  | 0 => ρ_ _
  | b + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (monoidalPowAddIso M a b) M

end

theorem locIsoOnBase_of_iso {S : Type} [CommRing S] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of S))
    {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' := fun s =>
  ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

theorem nonempty_dual_iso {X : Scheme.{0}} {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') (e : M ≅ M') : Nonempty (Scheme.Modules.dual M ≅ Scheme.Modules.dual M') := by
  obtain ⟨-, ⟨eM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  obtain ⟨-, ⟨eM'⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM'
  exact ⟨(isoOfTensorIsoUnit eM' ((e.symm ⊗ᵢ Iso.refl _) ≪≫ eM)).symm⟩

theorem nonempty_dual_dual_iso {X : Scheme.{0}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) :
    Nonempty (Scheme.Modules.dual (Scheme.Modules.dual M) ≅ M) := by
  obtain ⟨hd, ⟨eM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hM
  obtain ⟨-, ⟨edM⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hd
  exact ⟨isoOfTensorIsoUnit edM (β_ _ _ ≪≫ eM)⟩

theorem locIsoOnBase_dual {S : Type} [CommRing S] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of S))
    {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    (h : LocIsoOnBase g M M') : LocIsoOnBase g (Scheme.Modules.dual M) (Scheme.Modules.dual M') := by
  intro s
  obtain ⟨U, hsU, ⟨φ⟩⟩ := h s
  obtain ⟨e₁⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 (g ⁻¹ᵁ U).ι hM
  obtain ⟨e₂⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 (g ⁻¹ᵁ U).ι hM'
  obtain ⟨e₃⟩ := nonempty_dual_iso (hM.pullback _) (hM'.pullback _) φ
  exact ⟨U, hsU, ⟨e₁ ≪≫ e₃ ≪≫ e₂.symm⟩⟩

theorem isInvertible_mumfordBundle {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) {𝓛 : A.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) := by
  obtain ⟨hd, -⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 h𝓛
  exact Scheme.Modules.IsInvertible.tensor_monoidalV2 (h𝓛.pullback _)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2 (hd.pullback _) (hd.pullback _))

private theorem _root_.KerRoot.isInvertible_unit (X : Scheme.{0}) : Scheme.Modules.IsInvertible (𝟙_ X.Modules) :=
  Scheme.Modules.isInvertible_unit X

p2m_export "KerRoot" "isInvertible_unit"
theorem isInvertible_tensorPower {X : Scheme.{0}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) :
    ∀ n, Scheme.Modules.IsInvertible (Scheme.Modules.moduleTensorPower M n)
  | 0 => isInvertible_unit X
  | n + 1 => Scheme.Modules.IsInvertible.tensor_monoidalV2 (isInvertible_tensorPower hM n) hM

theorem nonempty_mumfordBundle_unit_iso {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) : Nonempty (mumfordBundle f L (𝟙_ A.Modules) ≅ 𝟙_ _) := by
  obtain ⟨-, ⟨e1⟩⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 (isInvertible_unit A)
  have eD : Scheme.Modules.dual (𝟙_ A.Modules) ≅ 𝟙_ _ := (λ_ _).symm ≪≫ e1
  refine ⟨?_⟩
  unfold mumfordBundle
  exact (Scheme.Modules.pullbackTensorUnitObjIso _ ⊗ᵢ
      (((Scheme.Modules.pullback _).mapIso eD ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _) ⊗ᵢ
        ((Scheme.Modules.pullback _).mapIso eD ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _))) ≪≫
    (λ_ _) ≪≫ (λ_ _)

end KerRoot

open KerRoot

section Slices

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
  (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (y : SchemeHomOver t f)

theorem KerRoot.locIsoOnBase_slice_unit :
    LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L (𝟙_ A.Modules)))
      (𝟙_ (pullback f t).Modules) := by
  obtain ⟨e⟩ := nonempty_mumfordBundle_unit_iso f L
  exact locIsoOnBase_of_iso _ ((Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _)

include hc hA in

theorem KerRoot.locIsoOnBase_slice_pullback_negMor (𝓛₀ : A.Modules) (h₀ : Scheme.Modules.IsInvertible 𝓛₀) :
    LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀)))
      ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛₀)) := by
  have E := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛₀) := isInvertible_mumfordBundle f L h₀
  have hΛy : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛₀)) :=
    hΛ.pullback _
  have hΛi : Scheme.Modules.IsInvertible
      ((Scheme.Modules.pullback (sliceAt f (L.inv t y))).obj (mumfordBundle f L 𝓛₀)) := hΛ.pullback _
  obtain ⟨hdy, -⟩ := Scheme.Modules.IsInvertible.dual_monoidalV2 hΛy
  obtain ⟨eB⟩ := nonempty_pullback_sliceAt_mumfordBundle_pullback_negMor_iso_of_commRing S f L hc 𝓛₀ h₀ R t y
  have hC := locIsoOnBase_pullback_negMor_prod_sliceAt_mumfordBundle_dual_of_commRing S f L hc hA 𝓛₀ h₀ R t (L.inv t y)
  have hD := locIsoOnBase_sliceAt_mumfordBundle_inv_dual_of_commRing S f L hc hA 𝓛₀ h₀ R t y
  have hD' := locIsoOnBase_dual (pullback.snd f t) hΛi hdy hD
  obtain ⟨eE⟩ := nonempty_dual_dual_iso hΛy
  exact E.trans (locIsoOnBase_of_iso _ eB) (E.trans hC (E.trans hD' (locIsoOnBase_of_iso _ eE)))

theorem KerRoot.locIsoOnBase_slice_mumfordBundle_tensorPow (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (U : (pullback f t).Modules)
    (hU : LocIsoOnBase (pullback.snd f t) ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L M)) U) :
    ∀ n : ℕ, LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L (Scheme.Modules.moduleTensorPower M n))) (mpow U n) := by
  have E := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  intro n
  induction n with
  | zero => exact KerRoot.locIsoOnBase_slice_unit f L R t y
  | succ n ih =>
    obtain ⟨e⟩ := nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing S f L (Scheme.Modules.moduleTensorPower M n) M
      (isInvertible_tensorPower hM n) hM y
    exact E.trans (locIsoOnBase_of_iso _ e) (LocIsoOnBase.tensor ih hU)

include hc hA in

theorem KerRoot.locIsoOnBase_slice_nsmul (𝓛₀ : A.Modules) (h₀ : Scheme.Modules.IsInvertible 𝓛₀) :
    ∀ n : ℕ, LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (sliceAt f (L.nsmul t n y))).obj (mumfordBundle f L 𝓛₀))
      (mpow ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛₀)) n) := by
  have E := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  intro n
  induction n with
  | zero => exact locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit_of_commRing f L 𝓛₀ h₀ R t
  | succ n ih =>
    show LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (sliceAt f (L.mul t (L.nsmul t n y) y))).obj (mumfordBundle f L 𝓛₀)) _
    exact E.trans (locIsoOnBase_sliceAt_mumfordBundle_mul_tensor_of_commRing S f L hc hA 𝓛₀ h₀ R t (L.nsmul t n y) y)
      (LocIsoOnBase.tensor ih (E.refl _))

end Slices

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (a b : ℕ) (hab : 1 ≤ a + b)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (y : SchemeHomOver t f) :
    MemKernel f L (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀) b) t y ↔
      MemKernel f L 𝓛₀ t (L.nsmul t (a + b) y) := by
  have E := LocIsoOnBase.equivalence (S := R) (pullback.snd f t)
  let N := (Scheme.Modules.pullback (negMor f L)).obj 𝓛₀
  let U := (Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L 𝓛₀)
  have hN : Scheme.Modules.IsInvertible N := h𝓛₀.pullback _
  have hUa := KerRoot.locIsoOnBase_slice_mumfordBundle_tensorPow f L R t y 𝓛₀ h𝓛₀ U (E.refl _) a
  have hUb := KerRoot.locIsoOnBase_slice_mumfordBundle_tensorPow f L R t y N hN U
    (KerRoot.locIsoOnBase_slice_pullback_negMor f L hc hA R t y 𝓛₀ h𝓛₀) b
  obtain ⟨e⟩ := nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing S f L
    (Scheme.Modules.moduleTensorPower 𝓛₀ a) (Scheme.Modules.moduleTensorPower N b) (isInvertible_tensorPower h𝓛₀ a) (isInvertible_tensorPower hN b) y
  have hL : LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (sliceAt f y)).obj
        (mumfordBundle f L (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower N b))) (mpow U (a + b)) :=
    E.trans (locIsoOnBase_of_iso _ e) (E.trans (LocIsoOnBase.tensor hUa hUb) (locIsoOnBase_of_iso _ (monoidalPowAddIso U a b)))
  have hR := KerRoot.locIsoOnBase_slice_nsmul f L hc hA R t y 𝓛₀ h𝓛₀ (a + b)
  constructor
  · intro h
    exact E.trans hR (E.trans (E.symm hL) h)
  · intro h
    exact E.trans hL (E.trans (E.symm hR) h)
end SymmetrisedPowerKernel
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian open AlgebraicGeometry.Polarisation hiding nonempty_pullback_sliceAt_mumfordBundle_tensor_iso_of_commRing

theorem AlgebraicGeometry.Polarisation.memKernel_symmetrisedPower_iff_memKernel_nsmul_add
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle S f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (a b : ℕ) (hab : 1 ≤ a + b)
    (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (y : SchemeHomOver t f) :
    MemKernel f L (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (negMor f L)).obj 𝓛₀) b) t y ↔
      MemKernel f L 𝓛₀ t (L.nsmul t (a + b) y) := by p2m_exact_reverting @_root_.FermatProofs.SymmetrisedPowerKernel.solution
end
