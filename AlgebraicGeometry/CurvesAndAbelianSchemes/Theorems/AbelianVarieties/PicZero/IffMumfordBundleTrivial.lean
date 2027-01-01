import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.MumfordBundleSlice
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RigidifiedLineBundles.PicardTrivialFromPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L M) ≅ 𝟙_ ((pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules)) := by
  obtain ⟨eMd⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).2
  constructor
  · rintro ⟨-, h⟩ x
    obtain ⟨ex⟩ := h x
    obtain ⟨eD⟩ := nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fst_translate_tensor_dual k f L M hM x
    exact ⟨eD ≪≫ (Scheme.Modules.pullback _).mapIso ((ex ⊗ᵢ Iso.refl _) ≪≫ eMd) ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso _⟩
  · intro h
    refine ⟨hM, fun x => ?_⟩
    obtain ⟨es⟩ := h x
    obtain ⟨eD⟩ := nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fst_translate_tensor_dual k f L M hM x

    let p := pullback.fst f (𝟙 (Spec (CommRingCat.of k)))
    let s : A ⟶ pullback f (𝟙 (Spec (CommRingCat.of k))) := pullback.lift (𝟙 A) f (by simp)
    have hs : s ≫ p = 𝟙 A := pullback.lift_fst _ _ _
    let E : Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback s ≅ 𝟭 A.Modules :=
      Scheme.Modules.pullbackComp s p ≪≫ Scheme.Modules.pullbackCongr hs ≪≫ Scheme.Modules.pullbackId A
    have e1 : (Scheme.Modules.pullback p).obj
        ((Scheme.Modules.pullback (L.translate x)).obj M ⊗ Scheme.Modules.dual M) ≅ 𝟙_ _ := eD.symm ≪≫ es
    have e2 : (Scheme.Modules.pullback (L.translate x)).obj M ⊗ Scheme.Modules.dual M ≅ 𝟙_ A.Modules :=
      (E.app _).symm ≪≫ (Scheme.Modules.pullback s).mapIso e1 ≪≫ Scheme.Modules.pullbackTensorUnitObjIso s
    have eDM : Scheme.Modules.dual M ⊗ M ≅ 𝟙_ A.Modules := (β_ _ _) ≪≫ eMd
    exact ⟨(ρ_ _).symm ≪≫ (Iso.refl _ ⊗ᵢ eDM.symm) ≪≫ (α_ _ _ _).symm ≪≫ (e2 ⊗ᵢ Iso.refl M) ≪≫ λ_ M⟩
end S_AlgebraicGeometry_Polarisation_inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L M) ≅ 𝟙_ ((pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_nonempty_mumfordBundle_iso_unit


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace PicZeroMumford

p2m_open "GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard CategoryTheory.MonoidalCategory"

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem triv_of_isInvertible_field (N : (Spec (CommRingCat.of k)).Modules) (hN : Scheme.Modules.IsInvertible N) :
    Nonempty (N ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hN.1 default
  have hall : ∀ p : ↥(Spec (CommRingCat.of k)), p ∈ U := fun p => by rw [Subsingleton.elim p default]; exact hU
  let s : Spec (CommRingCat.of k) ⟶ (U : Scheme.{0}) :=
    IsOpenImmersion.lift U.ι (𝟙 _) (by rintro p ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact hall _)
  have hs : s ≫ U.ι = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  exact ⟨((Scheme.Modules.pullbackId _).app N).symm ≪≫ ((Scheme.Modules.pullbackCongr hs).app N).symm ≪≫
    ((Scheme.Modules.pullbackComp s U.ι).app N).symm ≪≫ (Scheme.Modules.pullback s).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso s⟩

set_option maxHeartbeats 6400000 in
theorem main (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) [IsAlgClosed k]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔ Nonempty (mumfordBundle f L M ≅ 𝟙_ (pullback f f).Modules) := by
  have hslice := AlgebraicGeometry.Polarisation.inPicZero_iff_forall_nonempty_pullback_sliceAt_mumfordBundle_iso_unit
    k f L M hM

  have hbcs : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, baseChangeSnd f x = sliceAt f x := by
    intro x
    apply pullback.hom_ext
    · simp [baseChangeSnd, sliceAt, pullback.map]
    · simp [baseChangeSnd, sliceAt, pullback.map]
  constructor
  swap
  ·
    rintro ⟨Λe⟩
    exact hslice.mpr fun x => ⟨(Scheme.Modules.pullback (sliceAt f x)).mapIso Λe ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso (sliceAt f x)⟩
  intro hP
  have hsl := hslice.mp hP

  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : ConnectedSpace ↥A := by
    have h := hA.connectedFibres default
    have huniv : f.base ⁻¹' {default} = Set.univ := by
      ext a; simp [Subsingleton.elim (f.base a) default]
    rw [huniv] at h
    exact connectedSpace_iff_univ.mpr h
  have : IsIntegral A := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f

  let e₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := L.one (𝟙 (Spec (CommRingCat.of k)))
  let Mv := Scheme.Modules.dual M
  have hMv : Scheme.Modules.IsInvertible Mv := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1
  obtain ⟨D⟩ := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM).2

  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L M) :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 (hM.pullback _)
      (AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 (hMv.pullback _) (hMv.pullback _))

  let r : A ⟶ pullback f f := rigSection f f e₀
  have hr1 : r ≫ pullback.fst f f = f ≫ e₀.1 := pullback.lift_fst _ _ _
  have hr2 : r ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _
  have hrf : r ≫ (pullback.fst f f ≫ f) = f := by
    rw [← Category.assoc, hr1, Category.assoc, e₀.2, Category.comp_id]
  have hradd : r ≫ addMor f L = 𝟙 A := by
    have h := congrArg Subtype.val (L.mul_natural (pullback.fst f f ≫ f) f r hrf
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
    have h0 := L.one_natural (𝟙 (Spec (CommRingCat.of k))) f f (Category.comp_id f)
    have h1 : schemeHomOverComp r hrf (⟨pullback.fst f f, rfl⟩ : SchemeHomOver (pullback.fst f f ≫ f) f) = L.one f := by
      rw [← h0]; exact Subtype.ext hr1
    have h2 : schemeHomOverComp r hrf (⟨pullback.snd f f, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst f f ≫ f) f) = idPt f := Subtype.ext hr2
    rw [h1, h2, L.one_mul] at h
    exact h
  obtain ⟨T0⟩ := triv_of_isInvertible_field ((Scheme.Modules.pullback e₀.1).obj Mv) (hMv.pullback e₀.1)
  let R1 : (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (addMor f L)).obj M) ≅ M :=
    (Scheme.Modules.pullbackComp r (addMor f L)).app M ≪≫ (Scheme.Modules.pullbackCongr hradd).app M ≪≫
      (Scheme.Modules.pullbackId A).app M
  let R2 : (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj Mv) ≅ 𝟙_ A.Modules :=
    (Scheme.Modules.pullbackComp r (pullback.fst f f)).app Mv ≪≫ (Scheme.Modules.pullbackCongr hr1).app Mv ≪≫
      ((Scheme.Modules.pullbackComp f e₀.1).app Mv).symm ≪≫ (Scheme.Modules.pullback f).mapIso T0 ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso f
  let R3 : (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj Mv) ≅ Mv :=
    (Scheme.Modules.pullbackComp r (pullback.snd f f)).app Mv ≪≫ (Scheme.Modules.pullbackCongr hr2).app Mv ≪≫
      (Scheme.Modules.pullbackId A).app Mv
  have hrig : Nonempty ((Scheme.Modules.pullback r).obj (mumfordBundle f L M) ≅ SheafOfModules.unit A.ringCatSheaf) := by
    refine ⟨?_⟩
    change (Scheme.Modules.pullback r).obj (_ ⊗ (_ ⊗ _)) ≅ 𝟙_ A.Modules
    exact Scheme.Modules.pullbackTensorObjIso r _ _ ≪≫ (R1 ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso r _ _)) ≪≫
      (Iso.refl _ ⊗ᵢ (R2 ⊗ᵢ R3)) ≪≫ (Iso.refl _ ⊗ᵢ λ_ _) ≪≫ D
  let RLB : RigidifiedLineBundle f e₀ f := ⟨mumfordBundle f L M, hΛ, hrig⟩

  have hpts : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((RLB.pullbackAlong τ).L ≅ SheafOfModules.unit (pullback f (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf) := by
    intro τ
    obtain ⟨eτ⟩ := hsl τ
    exact ⟨(Scheme.Modules.pullbackCongr (hbcs τ)).app _ ≪≫ eτ⟩
  obtain ⟨eΛ⟩ := AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point
    k f e₀ f RLB hpts
  exact ⟨eΛ⟩

end PicZeroMumford

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔ Nonempty (mumfordBundle f L M ≅ 𝟙_ (pullback f f).Modules) :=
  PicZeroMumford.main L hc hA M hM
end S_AlgebraicGeometry_Polarisation_inPicZero_iff_nonempty_mumfordBundle_iso_unit
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    InPicZero f L M ↔ Nonempty (mumfordBundle f L M ≅ 𝟙_ (pullback f f).Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_inPicZero_iff_nonempty_mumfordBundle_iso_unit.solution
end
