import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedAdditive
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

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
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _))
    (ℓ : ℕ) :
    Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅
      𝓟.tensorPow ℓ) := by
  classical
  let P := pullback f f
  let w : P ⟶ Spec (CommRingCat.of k) := pullback.fst f f ≫ f
  let c : SchemeHomOver w f := ⟨pullback.fst f f, rfl⟩
  have hsnd : pullback.snd f f ≫ f = w := pullback.condition.symm
  let s : ℕ → SchemeHomOver w f := fun m => schemeHomOverComp (pullback.snd f f) hsnd (L.nsmul f m RelativeGroupLaw.idPoint)
  have hs : ∀ m, (s m).1 = pullback.snd f f ≫ L.schemeNsmul m := fun m => rfl

  have hn : ∀ m, pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul m)
      (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition) =
      pullback.lift c.1 (s m).1 (by rw [(s m).2, c.2]) := fun m => rfl
  induction ℓ with
  | zero =>

    have h0 : (s 0).1 = (L.one w).1 := by
      change (schemeHomOverComp (pullback.snd f f) hsnd (L.nsmul f 0 RelativeGroupLaw.idPoint)).1 = _
      rw [RelativeGroupLaw.nsmul_zero, L.one_natural]
    have hl : pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul 0)
        (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition) =
        pullback.lift c.1 (L.one w).1 (by rw [c.2, (L.one w).2]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, ← h0]
        exact (hs 0).symm
    obtain ⟨e⟩ := rigid_at f L hc hA g hdim c 𝓟 h₁
    exact ⟨(Scheme.Modules.pullbackCongr hl).app 𝓟 ≪≫ e⟩
  | succ m ih =>
    obtain ⟨eih⟩ := ih

    have hsucc : (s (m + 1)).1 = (L.mul w (s m) (s 1)).1 := by
      change (schemeHomOverComp (pullback.snd f f) hsnd (L.nsmul f (m + 1) RelativeGroupLaw.idPoint)).1 = _
      rw [RelativeGroupLaw.nsmul_succ, L.mul_natural]
      congr 2
      apply Subtype.ext
      change pullback.snd f f ≫ (RelativeGroupLaw.idPoint (f := f)).1 = pullback.snd f f ≫ L.schemeNsmul 1
      rw [show L.schemeNsmul 1 = (RelativeGroupLaw.idPoint (f := f)).1 from congrArg Subtype.val (L.nsmul_one_apply f RelativeGroupLaw.idPoint)]
    have hl : pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul (m + 1))
        (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition) =
        pullback.lift c.1 (L.mul w (s m) (s 1)).1 (by rw [(L.mul w (s m) (s 1)).2, c.2]) := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst]
      · rw [pullback.lift_snd, pullback.lift_snd, ← hsucc]
        exact (hs _).symm
    obtain ⟨e2⟩ := second_add f L hc hA g hdim (s m) (s 1) c 𝓟 h𝓟 h₁ h₂

    have h1 : pullback.lift c.1 (s 1).1 (by rw [(s 1).2, c.2]) = 𝟙 P := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.id_comp]
      · rw [pullback.lift_snd, Category.id_comp]
        change pullback.snd f f ≫ L.schemeNsmul 1 = pullback.snd f f
        rw [show L.schemeNsmul 1 = 𝟙 A from congrArg Subtype.val (L.nsmul_one_apply f RelativeGroupLaw.idPoint), Category.comp_id]
    have e1 : (Scheme.Modules.pullback (pullback.lift c.1 (s 1).1 (by rw [(s 1).2, c.2]))).obj 𝓟 ≅ 𝓟 :=
      (Scheme.Modules.pullbackCongr h1).app 𝓟 ≪≫ (Scheme.Modules.pullbackId P).app 𝓟
    refine ⟨(Scheme.Modules.pullbackCongr hl).app 𝓟 ≪≫ e2 ≪≫ (?_ ⊗ᵢ e1)⟩
    exact ((Scheme.Modules.pullbackCongr (hn m)).app 𝓟).symm ≪≫ eih
end
end S_AlgebraicGeometry_Polarisation_nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓟 : (pullback f f).Modules) (h𝓟 : Scheme.Modules.IsInvertible 𝓟)
    (h₁ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj 𝓟 ≅ 𝟙_ _))
    (h₂ : Nonempty ((Scheme.Modules.pullback (sliceAt f (RelativeGroupLaw.AlgPoints.toPoint (0 : L.AlgPoints hc k)))).obj
        ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj 𝓟) ≅ 𝟙_ _))
    (ℓ : ℕ) :
    Nonempty ((Scheme.Modules.pullback (pullback.lift (pullback.fst f f) (pullback.snd f f ≫ L.schemeNsmul ℓ)
          (by rw [Category.assoc, RelativeGroupLaw.schemeNsmul_over]; exact pullback.condition))).obj 𝓟 ≅
      𝓟.tensorPow ℓ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_oneProdNsmul_iso_tensorPow_of_birigidified.solution
end
