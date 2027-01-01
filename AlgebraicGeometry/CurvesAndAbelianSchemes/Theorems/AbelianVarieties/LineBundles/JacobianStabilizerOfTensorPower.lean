import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceMultiplicative
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceAtIdentityTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPowerMonoidal
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_tensor_iso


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
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 𝓛' : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛' : Scheme.Modules.IsInvertible 𝓛')
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) :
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
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_tensor_iso
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_mumfordBundle_tensor_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 𝓛' : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓛' : Scheme.Modules.IsInvertible 𝓛')
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L (𝓛 ⊗ 𝓛')) ≅ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) ⊗ (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛')) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_sliceAt_mumfordBundle_tensor_iso.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace StabilizerTensorPower

variable {S : Type} [CommRing S] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of S))

theorem locIso_iff (M M' : X.Modules) : LocIsoOnBase g M M' ↔ Scheme.Modules.LocallyIsoOver g M M' := Iff.rfl

theorem locIso_trans {M M' M'' : X.Modules} (h : LocIsoOnBase g M M') (h' : LocIsoOnBase g M' M'') : LocIsoOnBase g M M'' :=
  (locIso_iff g M M'').mpr (((locIso_iff g M M').mp h).trans ((locIso_iff g M' M'').mp h'))

theorem locIso_of_iso {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' :=
  (locIso_iff g M M').mpr (Scheme.Modules.LocallyIsoOver.of_iso g e)

theorem locIso_tensor {M M' N N' : X.Modules} (h : LocIsoOnBase g M M') (h' : LocIsoOnBase g N N') :
    LocIsoOnBase g (M ⊗ N) (M' ⊗ N') := by
  intro s
  obtain ⟨U, hU, ⟨eU⟩⟩ := h s
  obtain ⟨V, hV, ⟨eV⟩⟩ := h' s
  refine ⟨U ⊓ V, ⟨hU, hV⟩, ⟨?_⟩⟩
  exact Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫
    tensorIso (Scheme.Modules.LocallyIsoOver.restrict (q := g) inf_le_left eU)
      (Scheme.Modules.LocallyIsoOver.restrict (q := g) inf_le_right eV) ≪≫
    (Scheme.Modules.pullbackTensorObjIso _ _ _).symm

end StabilizerTensorPower

open StabilizerTensorPower

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (j : ℕ)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
    (hx : L.IsInStabilizer (𝓜.tensorPow j) t x) :
    L.IsInStabilizer 𝓜 t (letI := L.pointGroup t; x ^ j) := by
  let := L.pointGroup t

  have hA' : ∀ n : ℕ, Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L (𝓜.tensorPow n)) ≅
      ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓜)).tensorPow n) := by
    intro n
    induction n with
    | zero =>

      obtain ⟨-, ⟨e1⟩⟩ := (Scheme.Modules.isInvertible_unit A).dual_monoidalV2

      have edual : Scheme.Modules.dual (𝟙_ A.Modules) ≅ 𝟙_ A.Modules := (λ_ _).symm ≪≫ e1
      refine ⟨(Scheme.Modules.pullback (sliceAt f x)).mapIso
        (tensorIso (Scheme.Modules.pullbackTensorUnitObjIso _)
          (tensorIso ((Scheme.Modules.pullback _).mapIso edual ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _)
            ((Scheme.Modules.pullback _).mapIso edual ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _)) ≪≫
          (λ_ _) ≪≫ (λ_ _)) ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _⟩
    | succ n ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨e'⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_mumfordBundle_tensor_iso
        k f L (𝓜.tensorPow n) 𝓜 (h𝓜.tensorPow_monoidalV2 n) h𝓜 x
      exact ⟨e' ≪≫ tensorIso e (Iso.refl _)⟩

  have hB : ∀ n : ℕ, LocIsoOnBase (pullback.snd f t)
      ((Scheme.Modules.pullback (sliceAt f (x ^ n))).obj (mumfordBundle f L 𝓜))
      (((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓜)).tensorPow n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact AlgebraicGeometry.Polarisation.locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit k f L 𝓜 h𝓜 R t
    | succ n ih =>
      rw [pow_succ]
      exact locIso_trans _
        (AlgebraicGeometry.Polarisation.locIsoOnBase_sliceAt_mumfordBundle_mul_tensor k f L hc hA 𝓜 h𝓜 R t (x ^ n) x)
        (locIso_tensor _ ih (locIso_of_iso _ (Iso.refl _)))

  have h1 := (AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit
    k f L (𝓜.tensorPow j) (h𝓜.tensorPow_monoidalV2 j) R t x).mp hx
  obtain ⟨eA⟩ := hA' j
  have h2 : LocIsoOnBase (pullback.snd f t)
      (((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓜)).tensorPow j) (𝟙_ _) :=
    locIso_trans _ (locIso_of_iso _ eA.symm) h1
  exact (AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit
    k f L 𝓜 h𝓜 R t (x ^ j)).mpr (locIso_trans _ (hB j) h2)
end S_GoodReductionJacobian_RelativeGroupLaw_isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (j : ℕ)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
    (hx : L.IsInStabilizer (𝓜.tensorPow j) t x) :
    L.IsInStabilizer 𝓜 t (letI := L.pointGroup t; x ^ j) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle.solution
end
