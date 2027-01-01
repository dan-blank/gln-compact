import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedAdditive
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPowerMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfPoints
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_iso_unit_of_tensorPow_iso_unit_of_birigidified


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation AlgebraicGeometry.RelPicard CerednikDrinfeld.QM"

namespace PowSecond

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
  (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
include hA hdim

omit hA hdim in

def addPt {W : Scheme.{0}} {w : W ⟶ Spec (CommRingCat.of k)} (a b : SchemeHomOver w f) : SchemeHomOver w f := L.mul w a b

theorem first_add {W : Scheme.{0}} {w : W ⟶ Spec (CommRingCat.of k)} (a b c : SchemeHomOver w f)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓠 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (pullback.lift (L.mul w a b).1 c.1 (by rw [(L.mul w a b).2, c.2]))).obj 𝓠 ≅
      (Scheme.Modules.pullback (pullback.lift a.1 c.1 (by rw [a.2, c.2]))).obj 𝓠 ⊗
      (Scheme.Modules.pullback (pullback.lift b.1 c.1 (by rw [b.2, c.2]))).obj 𝓠) := by
  classical
  obtain ⟨e⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_addMorProd_iso_tensor_of_birigidified k f L hc hA g hdim 𝓠 h𝓠 h₁ h₂

  let ab : W ⟶ pullback f f := pullback.lift a.1 b.1 (by rw [a.2, b.2])
  have hab : ab ≫ (pullback.fst f f ≫ f) = w := by rw [← Category.assoc, pullback.lift_fst, a.2]
  let ψ : W ⟶ pullback (pullback.fst f f ≫ f) f := pullback.lift ab c.1 (by rw [hab, c.2])
  have hψ1 : ψ ≫ pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ addMor f L) (pullback.snd (pullback.fst f f ≫ f) f)
      (by rw [Category.assoc, addMor_over]; exact pullback.condition) =
      pullback.lift (L.mul w a b).1 c.1 (by rw [(L.mul w a b).2, c.2]) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst]

      have hnat := L.mul_natural (pullback.fst f f ≫ f) w ab hab ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩
      have e1 : schemeHomOverComp ab hab ⟨pullback.fst f f, rfl⟩ = a := Subtype.ext (pullback.lift_fst _ _ _)
      have e2 : schemeHomOverComp ab hab ⟨pullback.snd f f, pullback.condition.symm⟩ = b := Subtype.ext (pullback.lift_snd _ _ _)
      rw [e1, e2] at hnat
      exact congrArg Subtype.val hnat
    · simp only [Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  have hψ2 : ψ ≫ pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.fst f f) (pullback.snd (pullback.fst f f ≫ f) f)
      (by rw [Category.assoc]; exact pullback.condition) = pullback.lift a.1 c.1 (by rw [a.2, c.2]) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  have hψ3 : ψ ≫ pullback.lift (pullback.fst (pullback.fst f f ≫ f) f ≫ pullback.snd f f) (pullback.snd (pullback.fst f f ≫ f) f)
      (by rw [Category.assoc, ← pullback.condition (f := f) (g := f)]; exact pullback.condition) = pullback.lift b.1 c.1 (by rw [b.2, c.2]) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · simp only [Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  let Pψ := Scheme.Modules.pullback ψ
  refine ⟨?_⟩
  calc _ ≅ Pψ.obj _ := ((Scheme.Modules.pullbackCongr hψ1).app 𝓠).symm ≪≫ ((Scheme.Modules.pullbackComp ψ _).app 𝓠).symm
    _ ≅ Pψ.obj _ ⊗ Pψ.obj _ := Pψ.mapIso e ≪≫ Scheme.Modules.pullbackTensorObjIso ψ _ _
    _ ≅ _ ⊗ _ := (((Scheme.Modules.pullbackComp ψ _).app 𝓠) ≪≫ (Scheme.Modules.pullbackCongr hψ2).app 𝓠) ⊗ᵢ
        (((Scheme.Modules.pullbackComp ψ _).app 𝓠) ≪≫ (Scheme.Modules.pullbackCongr hψ3).app 𝓠)

omit hA hdim in
theorem lift_comp_pullbackSymmetry {W : Scheme.{0}} (a c : W ⟶ A) (h : a ≫ f = c ≫ f) :
    pullback.lift a c h ≫ (pullbackSymmetry f f).hom = pullback.lift c a h.symm := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_snd, pullback.lift_fst]
  · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullback.lift_snd]

omit hA hdim in
theorem pullbackSymmetry_hom_hom : (pullbackSymmetry f f).hom ≫ (pullbackSymmetry f f).hom = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, Category.id_comp]
  · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst, Category.id_comp]

theorem second_add {W : Scheme.{0}} {w : W ⟶ Spec (CommRingCat.of k)} (a b c : SchemeHomOver w f)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓠 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (pullback.lift c.1 (L.mul w a b).1 (by rw [(L.mul w a b).2, c.2]))).obj 𝓠 ≅
      (Scheme.Modules.pullback (pullback.lift c.1 a.1 (by rw [a.2, c.2]))).obj 𝓠 ⊗
      (Scheme.Modules.pullback (pullback.lift c.1 b.1 (by rw [b.2, c.2]))).obj 𝓠) := by
  classical
  let σ := (pullbackSymmetry f f).hom
  let 𝓠' := (Scheme.Modules.pullback σ).obj 𝓠
  have h𝓠' : Scheme.Modules.IsInvertible 𝓠' := h𝓠.pullback σ
  have h₂' : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠') ≅ 𝟙_ _) := by
    obtain ⟨e⟩ := h₁
    refine ⟨(Scheme.Modules.pullback _).mapIso (((Scheme.Modules.pullbackComp σ σ).app 𝓠) ≪≫
      (Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_hom f)).app 𝓠 ≪≫ (Scheme.Modules.pullbackId _).app 𝓠) ≪≫ e⟩
  obtain ⟨e⟩ := first_add f L hc hA g hdim a b c 𝓠' h𝓠' h₂ h₂'

  have tr : ∀ (x : W ⟶ A) (hx : x ≫ f = c.1 ≫ f),
      (Scheme.Modules.pullback (pullback.lift x c.1 hx)).obj 𝓠' ≅ (Scheme.Modules.pullback (pullback.lift c.1 x hx.symm)).obj 𝓠 :=
    fun x hx => (Scheme.Modules.pullbackComp _ σ).app 𝓠 ≪≫ (Scheme.Modules.pullbackCongr (lift_comp_pullbackSymmetry f x c.1 hx)).app 𝓠
  exact ⟨(tr _ _).symm ≪≫ e ≪≫ ((tr _ _) ⊗ᵢ (tr _ _))⟩

theorem rigid_at {W : Scheme.{0}} {w : W ⟶ Spec (CommRingCat.of k)} (c : SchemeHomOver w f)
    (𝓠 : (pullback f f).Modules)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓠 ≅ 𝟙_ _)) :
    Nonempty ((Scheme.Modules.pullback (pullback.lift c.1 (L.one w).1 (by rw [c.2, (L.one w).2]))).obj 𝓠 ≅ 𝟙_ _) := by
  classical
  obtain ⟨e⟩ := h₁
  let t₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k))
  have : IsIso t₀ := by rw [show t₀ = 𝟙 _ from specMap_algebraMap_self]; infer_instance
  let ψ : W ⟶ Spec (CommRingCat.of k) := w ≫ inv t₀
  have hψ : ψ ≫ t₀ = w := by simp [ψ]
  let μ : W ⟶ pullback f t₀ := pullback.lift c.1 ψ (by rw [c.2, hψ])
  have hone : (L.one w).1 = ψ ≫ (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)).1 := by
    rw [RelativeGroupLaw.AlgPoints.toPoint_zero, ← L.one_natural t₀ w ψ hψ]; rfl
  have hμ : μ ≫ sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)) =
      pullback.lift c.1 (L.one w).1 (by rw [c.2, (L.one w).2]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, sliceAt, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, sliceAt, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hone]
  exact ⟨((Scheme.Modules.pullbackCongr hμ).app 𝓠).symm ≪≫ ((Scheme.Modules.pullbackComp μ _).app 𝓠).symm ≪≫
    (Scheme.Modules.pullback μ).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso μ⟩

end PowSecond

open PowSecond in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (n : ℕ) (hn : 0 < n)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓠 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _))
    (hpow : Nonempty (𝓠.tensorPow n ≅ 𝟙_ _)) :
    Nonempty (𝓠 ≅ 𝟙_ (pullback f f).Modules) := by
  classical
  obtain ⟨epow⟩ := hpow
  have : IsProper f := hA.proper
  have : IsIntegral A := hA.isIntegral_of_field
  have hk1 : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (CommRingCat.of k)) := specMap_algebraMap_self
  let pt1 : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := 𝟙 _
  let ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := L.one (𝟙 _)

  let W : Scheme.{0} := pullback f (𝟙 (Spec (CommRingCat.of k)))
  let w : W ⟶ Spec (CommRingCat.of k) := pullback.snd f (𝟙 _) ≫ 𝟙 _
  let c : SchemeHomOver w f := ⟨pullback.fst f (𝟙 _), by rw [pullback.condition]⟩
  let sp : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver w f :=
    fun x => schemeHomOverComp (pullback.snd f (𝟙 _)) rfl x
  have hslice : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      sliceAt f x = pullback.lift c.1 (sp x).1 (by rw [(sp x).2, c.2]) := fun x => rfl
  let Q_ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → W.Modules := fun x => (Scheme.Modules.pullback (sliceAt f x)).obj 𝓠

  have hmulQ : ∀ x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty (Q_ (L.mul (𝟙 _) x y) ≅ Q_ x ⊗ Q_ y) := by
    intro x y
    have hsp : (sp (L.mul (𝟙 _) x y)).1 = (L.mul w (sp x) (sp y)).1 := by
      change (schemeHomOverComp (pullback.snd f (𝟙 _)) rfl (L.mul (𝟙 _) x y)).1 = _
      rw [L.mul_natural]
    have hl : sliceAt f (L.mul (𝟙 _) x y) = pullback.lift c.1 (L.mul w (sp x) (sp y)).1 (by rw [(L.mul w (sp x) (sp y)).2, c.2]) := by
      rw [hslice]; congr 1
    obtain ⟨e⟩ := second_add f L hc hA g hdim (sp x) (sp y) c 𝓠 h𝓠 h₁ h₂
    exact ⟨(Scheme.Modules.pullbackCongr hl).app 𝓠 ≪≫ e⟩

  have hQone : Nonempty (Q_ (L.one (𝟙 _)) ≅ 𝟙_ _) := by
    have hsp : (sp (L.one (𝟙 _))).1 = (L.one w).1 := by
      change (schemeHomOverComp (pullback.snd f (𝟙 _)) rfl (L.one (𝟙 _))).1 = _
      rw [L.one_natural]
    have hl : sliceAt f (L.one (𝟙 _)) = pullback.lift c.1 (L.one w).1 (by rw [c.2, (L.one w).2]) := by
      rw [hslice]; congr 1
    obtain ⟨e⟩ := rigid_at f L hc hA g hdim c 𝓠 h₁
    exact ⟨(Scheme.Modules.pullbackCongr hl).app 𝓠 ≪≫ e⟩

  have hpowQ : ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (m : ℕ),
      Nonempty (Q_ (nsmulPt L (𝟙 _) m P) ≅ (Q_ P).tensorPow m) := by
    intro P m
    induction m with
    | zero => exact hQone
    | succ m ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨e'⟩ := hmulQ (nsmulPt L (𝟙 _) m P) P
      exact ⟨e' ≪≫ whiskerRightIso e _⟩

  have hall : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, Nonempty (Q_ τ ≅ 𝟙_ _) := by
    intro τ
    obtain ⟨P, hP⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative k L hc hA n hn.ne' τ
    obtain ⟨e⟩ := hpowQ P n
    rw [hP] at e
    obtain ⟨e2⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 (sliceAt f P) 𝓠 n
    exact ⟨e ≪≫ e2.symm ≪≫ (Scheme.Modules.pullback _).mapIso epow ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _⟩

  have hrig : Nonempty ((Scheme.Modules.pullback (rigSection f f ε)).obj 𝓠 ≅ 𝟙_ A.Modules) := by

    let c' : SchemeHomOver f f := ⟨𝟙 A, Category.id_comp f⟩
    have hone : (L.one f).1 = f ≫ ε.1 := by
      rw [← L.one_natural (𝟙 _) f f (Category.comp_id f)]; rfl
    have hr : rigSection f f ε = pullback.lift c'.1 (L.one f).1 (by rw [c'.2, (L.one f).2]) ≫ (pullbackSymmetry f f).hom := by
      rw [lift_comp_pullbackSymmetry]
      unfold rigSection
      congr 1
      exact hone.symm
    have h₂' : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠)) ≅ 𝟙_ _) := by
      obtain ⟨e⟩ := h₁
      exact ⟨(Scheme.Modules.pullback _).mapIso (((Scheme.Modules.pullbackComp _ _).app 𝓠) ≪≫
        (Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_hom f)).app 𝓠 ≪≫ (Scheme.Modules.pullbackId _).app 𝓠) ≪≫ e⟩
    obtain ⟨e⟩ := rigid_at f L hc hA g hdim c' ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) h₂
    exact ⟨(Scheme.Modules.pullbackCongr hr).app 𝓠 ≪≫ ((Scheme.Modules.pullbackComp _ _).app 𝓠).symm ≪≫ e⟩
  let M : RigidifiedLineBundle f ε f := ⟨𝓠, h𝓠, hrig⟩
  have hM : ∀ τ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      Nonempty ((M.pullbackAlong τ).L ≅ SheafOfModules.unit (pullback f (𝟙 (Spec (CommRingCat.of k)))).ringCatSheaf) := by
    intro τ
    have hb : baseChangeSnd f τ = sliceAt f τ := by
      unfold baseChangeSnd sliceAt
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, Category.comp_id]
      · rw [pullback.lift_snd, pullback.lift_snd]
    obtain ⟨e⟩ := hall τ
    exact ⟨(Scheme.Modules.pullbackCongr hb).app 𝓠 ≪≫ e⟩
  exact AlgebraicGeometry.RelPicard.RigidifiedLineBundle.nonempty_iso_unit_of_forall_pullbackAlong_point k f ε f M hM
end
end S_AlgebraicGeometry_Polarisation_nonempty_iso_unit_of_tensorPow_iso_unit_of_birigidified
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_iso_unit_of_tensorPow_iso_unit_of_birigidified
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (n : ℕ) (hn : 0 < n)
    (𝓠 : (pullback f f).Modules) (h𝓠 : Scheme.Modules.IsInvertible 𝓠)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓠 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓠) ≅ 𝟙_ _))
    (hpow : Nonempty (𝓠.tensorPow n ≅ 𝟙_ _)) :
    Nonempty (𝓠 ≅ 𝟙_ (pullback f f).Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_iso_unit_of_tensorPow_iso_unit_of_birigidified.solution
end
