import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.IffMumfordBundleTrivial
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_negMor_iso_dual_of_inPicZero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace NegDual

p2m_open "GoodReductionJacobian AlgebraicGeometry.Polarisation CategoryTheory.MonoidalCategory"

variable {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)

theorem inv_natural {T T' : Scheme.{0}} (s : T ⟶ Spec (CommRingCat.of k)) (s' : T' ⟶ Spec (CommRingCat.of k))
    (ψ : T' ⟶ T) (hψ : ψ ≫ s = s') (x : SchemeHomOver s f) :
    schemeHomOverComp ψ hψ (L.inv s x) = L.inv s' (schemeHomOverComp ψ hψ x) := by
  let := L.pointGroup s'
  apply eq_inv_of_mul_eq_one_left
  change L.mul s' (schemeHomOverComp ψ hψ (L.inv s x)) (schemeHomOverComp ψ hψ x) = L.one s'
  rw [← L.mul_natural s s' ψ hψ, L.inv_mul_cancel, L.one_natural s s' ψ hψ]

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
    (M : A.Modules) (hM : InPicZero f L M) :
    Nonempty ((Scheme.Modules.pullback (negMor f L)).obj M ≅ Scheme.Modules.dual M) := by
  obtain ⟨Λ⟩ := (AlgebraicGeometry.Polarisation.inPicZero_iff_nonempty_mumfordBundle_iso_unit k f L hc hA M hM.1).mp hM
  obtain ⟨D⟩ := (AlgebraicGeometry.Scheme.Modules.IsInvertible.dual_monoidalV2 hM.1).2

  let Mv := Scheme.Modules.dual M
  let n := negMor f L
  let e₀ := L.one (𝟙 (Spec (CommRingCat.of k)))

  let γ : A ⟶ pullback f f := pullback.lift (𝟙 A) n ((Category.id_comp f).trans (negMor_over f L).symm)
  have hγ1 : γ ≫ pullback.fst f f = 𝟙 A := pullback.lift_fst _ _ _
  have hγ2 : γ ≫ pullback.snd f f = n := pullback.lift_snd _ _ _
  have hγf : γ ≫ (pullback.fst f f ≫ f) = f := by rw [← Category.assoc, hγ1, Category.id_comp]

  have hγadd : γ ≫ addMor f L = f ≫ e₀.1 := by
    have h := congrArg Subtype.val (L.mul_natural (pullback.fst f f ≫ f) f γ hγf
      ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
    have h1 : schemeHomOverComp γ hγf (⟨pullback.fst f f, rfl⟩ : SchemeHomOver (pullback.fst f f ≫ f) f) = idPt f :=
      Subtype.ext hγ1
    have h2 : schemeHomOverComp γ hγf (⟨pullback.snd f f, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst f f ≫ f) f) = L.inv f (idPt f) := Subtype.ext hγ2
    rw [h1, h2, L.mul_inv_cancel] at h
    have h3 := congrArg Subtype.val (L.one_natural (𝟙 (Spec (CommRingCat.of k))) f f (Category.comp_id f))
    change f ≫ e₀.1 = (L.one f).1 at h3
    rw [h3]
    exact h

  have hn2 : n ≫ n = 𝟙 A := by
    have h := congrArg Subtype.val (inv_natural L f f n (negMor_over f L) (idPt f))
    have h1 : schemeHomOverComp n (negMor_over f L) (idPt f) = L.inv f (idPt f) := Subtype.ext (Category.comp_id _)
    rw [h1] at h
    let := L.pointGroup f
    have h2 : L.inv f (L.inv f (idPt f)) = idPt f := inv_inv (idPt f)
    rw [h2] at h
    exact h

  obtain ⟨T0⟩ := triv_of_isInvertible_field ((Scheme.Modules.pullback e₀.1).obj M) (hM.1.pullback e₀.1)
  let T1 : (Scheme.Modules.pullback γ).obj ((Scheme.Modules.pullback (addMor f L)).obj M) ≅ 𝟙_ A.Modules :=
    (Scheme.Modules.pullbackComp γ (addMor f L)).app M ≪≫ (Scheme.Modules.pullbackCongr hγadd).app M ≪≫
      ((Scheme.Modules.pullbackComp f e₀.1).app M).symm ≪≫ (Scheme.Modules.pullback f).mapIso T0 ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso f
  let T2 : (Scheme.Modules.pullback γ).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj Mv) ≅ Mv :=
    (Scheme.Modules.pullbackComp γ (pullback.fst f f)).app Mv ≪≫ (Scheme.Modules.pullbackCongr hγ1).app Mv ≪≫
      (Scheme.Modules.pullbackId A).app Mv
  let T3 : (Scheme.Modules.pullback γ).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj Mv) ≅
      (Scheme.Modules.pullback n).obj Mv :=
    (Scheme.Modules.pullbackComp γ (pullback.snd f f)).app Mv ≪≫ (Scheme.Modules.pullbackCongr hγ2).app Mv

  have E : Nonempty (Mv ⊗ (Scheme.Modules.pullback n).obj Mv ≅ 𝟙_ A.Modules) := by
    refine ⟨?_⟩
    refine ?_ ≪≫ (Scheme.Modules.pullback γ).mapIso Λ ≪≫ Scheme.Modules.pullbackTensorUnitObjIso γ

    refine ?_ ≪≫ (Scheme.Modules.pullbackTensorObjIso γ _ _).symm
    refine ?_ ≪≫ (T1.symm ⊗ᵢ (Scheme.Modules.pullbackTensorObjIso γ _ _).symm)
    refine ?_ ≪≫ (Iso.refl _ ⊗ᵢ (T2.symm ⊗ᵢ T3.symm))
    exact (λ_ _).symm
  obtain ⟨E⟩ := E

  have F : (Scheme.Modules.pullback n).obj Mv ≅ M :=
    (λ_ _).symm ≪≫ (D.symm ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ E) ≪≫ ρ_ _

  refine ⟨((Scheme.Modules.pullback n).mapIso F).symm ≪≫ (Scheme.Modules.pullbackComp n n).app Mv ≪≫
    (Scheme.Modules.pullbackCongr hn2).app Mv ≪≫ (Scheme.Modules.pullbackId A).app Mv⟩

end NegDual

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : InPicZero f L M) :
    Nonempty ((Scheme.Modules.pullback (negMor f L)).obj M ≅ Scheme.Modules.dual M) :=
  NegDual.main L hc hA M hM
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_negMor_iso_dual_of_inPicZero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_negMor_iso_dual_of_inPicZero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f) (M : A.Modules) (hM : InPicZero f L M) :
    Nonempty ((Scheme.Modules.pullback (negMor f L)).obj M ≅ Scheme.Modules.dual M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_negMor_iso_dual_of_inPicZero.solution
end
