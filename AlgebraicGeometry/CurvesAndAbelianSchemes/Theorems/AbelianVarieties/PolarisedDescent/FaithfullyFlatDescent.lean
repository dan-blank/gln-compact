import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FaithfullyFlatEffectiveDescent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.FrameOfLinearCombination
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.ClosedImmersionOfSpan
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.QuasiCompactSeparatedFaithfullyFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.PullbackOfDescentDatum
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoFaithfullyFlatDescent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedAdditive
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoOverProductRing
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_nerve_of_iso_pullbacks_of_three_le_of_rigidified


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
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_pi_localizationAway_of_three_le.RigidifiedPolarisedComparison (specMap_comp)
theorem Cmp.comp {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] {φ : S →+* S'} {ψ : S' →+* S''}
    {u : PolarisedAbelianScheme g d n S} {u' : PolarisedAbelianScheme g d n S'} {u'' : PolarisedAbelianScheme g d n S''}
    {a : u'.A ⟶ u.A} {b : u''.A ⟶ u'.A} (ha : Cmp φ u u' a) (hb : Cmp ψ u' u'' b) :
    Cmp (ψ.comp φ) u u'' (b ≫ a) := by
  have hsq : CategoryTheory.IsPullback (b ≫ a) u''.f u.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [specMap_comp]; exact hb.sq.paste_horiz ha.sq
  refine ⟨hsq, ?_, ?_⟩
  · intro T t x y
    rw [← Category.assoc, hb.mul, ha.mul]
    exact mul_val_congr' u.L (by rw [specMap_comp, Category.assoc]) _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  · intro i
    rw [← Category.assoc, hb.lev, Category.assoc, ha.lev, ← Category.assoc, specMap_comp]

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
    rw [hm.sq.w, specMap_comp, Category.assoc]
  let b : w.A ⟶ u'.A := ha.sq.lift m (w.f ≫ Spec.map (CommRingCat.ofHom ψ)) hw
  have hb₁ : b ≫ a = m := ha.sq.lift_fst _ _ _
  have hb₂ : b ≫ u'.f = w.f ≫ Spec.map (CommRingCat.ofHom ψ) := ha.sq.lift_snd _ _ _
  have hsq : CategoryTheory.IsPullback b w.f u'.f (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ hb₂ ha.sq
    rw [hb₁, ← specMap_comp]
    exact hm.sq
  refine ⟨b, hb₁, hsq, ?_, ?_⟩
  · intro T t x y
    apply ha.sq.hom_ext
    · rw [Category.assoc, hb₁, hm.mul, ha.mul]
      exact mul_val_congr' u.L (by rw [specMap_comp, Category.assoc]) _ _ _ _
        (show x.1 ≫ m = (x.1 ≫ b) ≫ a by rw [Category.assoc, hb₁])
        (show y.1 ≫ m = (y.1 ≫ b) ≫ a by rw [Category.assoc, hb₁])
    · simp only [Category.assoc, hb₂, reassoc_of% (w.L.mul t x y).2]
      exact ((u'.L.mul _ _ _).2).symm
  · intro i
    apply ha.sq.hom_ext
    · rw [Category.assoc, hb₁, hm.lev, Category.assoc, ha.lev, ← Category.assoc, specMap_comp]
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

open FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_addMorProd_iso_tensor_of_birigidified.BirigidifiedAdditivity (pbComp)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le_of_rigidified.RigidifiedPolarisedComparison (unit_g)
open RigidifiedPolarisedComparison in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_nerve_of_iso_pullbacks_of_three_le_of_rigidified
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u' : PolarisedAbelianScheme g d n S')

    (hrig : Nonempty ((Scheme.Modules.pullback (u'.L.one (𝟙 _)).1).obj u'.pol ≅ SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf))
    (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) :
    ∃ (v'' : PolarisedAbelianScheme g d n (S' ⊗[S] S')) (a₁ a₂ : v''.A ⟶ u'.A)
      (ha₁ : CategoryTheory.IsPullback a₁ v''.f u'.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
      (ha₂ : CategoryTheory.IsPullback a₂ v''.f u'.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
      (v''' : PolarisedAbelianScheme g d n (S' ⊗[S] (S' ⊗[S] S'))) (b₁₂ b₁₃ b₂₃ : v'''.A ⟶ v''.A)
      (_ : CategoryTheory.IsPullback b₁₂ v'''.f v''.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
      (_ : CategoryTheory.IsPullback b₁₃ v'''.f v''.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
      (_ : CategoryTheory.IsPullback b₂₃ v'''.f v''.f (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom))),

      (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (x y : SchemeHomOver t' v''.f),
        (v''.L.mul t' x y).1 ≫ a₁ =
          (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom))
            ⟨x.1 ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ a₁, by rw [Category.assoc, ha₁.w, ← Category.assoc, y.2]⟩).1) ∧
      (∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (S' ⊗[S] S'))) (x y : SchemeHomOver t' v''.f),
        (v''.L.mul t' x y).1 ≫ a₂ =
          (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom))
            ⟨x.1 ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ a₂, by rw [Category.assoc, ha₂.w, ← Category.assoc, y.2]⟩).1) ∧

      (∀ i, (v''.P i).1 ≫ a₁ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1) ∧
      (∀ i, (v''.P i).1 ≫ a₂ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ (u'.P i).1) ∧

      b₁₂ ≫ a₁ = b₁₃ ≫ a₁ ∧ b₁₂ ≫ a₂ = b₂₃ ≫ a₁ ∧ b₁₃ ≫ a₂ = b₂₃ ≫ a₂ ∧

      Nonempty ((Scheme.Modules.pullback a₁).obj u'.pol ≅ (Scheme.Modules.pullback a₂).obj u'.pol) := by
  classical

  set i₁ := (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom with hi₁
  set i₂ := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom with hi₂
  set q₁₂ := (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom with hq₁₂
  set q₁₃ := (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom with hq₁₃
  set q₂₃ := (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom with hq₂₃

  have E1 : q₁₂.comp i₁ = q₁₃.comp i₁ := by
    rw [hq₁₂, hq₁₃, hi₁]; ext a
    simp [Algebra.TensorProduct.includeLeft_apply]
  have E2 : q₁₂.comp i₂ = q₂₃.comp i₁ := by
    rw [hq₁₂, hq₂₃, hi₁, hi₂]; ext a
    simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
  have E3 : q₂₃.comp i₂ = q₁₃.comp i₂ := by
    rw [hq₁₃, hq₂₃, hi₂]; ext a
    simp [Algebra.TensorProduct.includeRight_apply]

  have hn''' : IsUnit ((n : ℕ) : S' ⊗[S] (S' ⊗[S] S')) := by
    simpa only [map_natCast] using hn'.map (algebraMap S (S' ⊗[S] (S' ⊗[S] S')))

  obtain ⟨v'', hv''⟩ := PolarisedAbelianScheme.exists_isPullback i₁ u'
  obtain ⟨v₂, hv₂⟩ := PolarisedAbelianScheme.exists_isPullback i₂ u'
  obtain ⟨e, he, hemul, heP, hepol⟩ := hdesc v'' v₂ hv'' hv₂
  obtain ⟨a₁, ha₁, ⟨epol₁⟩⟩ := Cmp.of_isPullback hv''
  obtain ⟨a₂', ha₂', ⟨epol₂'⟩⟩ := Cmp.of_isPullback hv₂
  have ha₂ : Cmp i₂ u' v'' (e.hom ≫ a₂') := ha₂'.of_iso e he hemul heP

  obtain ⟨v''', hv'''⟩ := PolarisedAbelianScheme.exists_isPullback q₁₂ v''
  obtain ⟨b₁₂, hb₁₂, ⟨epol₁₂⟩⟩ := Cmp.of_isPullback hv'''
  obtain ⟨b₁₃, hb₁₃a, hb₁₃⟩ := Cmp.lift (ψ := q₁₃) (χ := q₁₃.comp i₁) rfl ha₁ ((ha₁.comp hb₁₂).congr E1)
  obtain ⟨b₂₃, hb₂₃a, hb₂₃⟩ := Cmp.lift (ψ := q₂₃) (χ := q₂₃.comp i₁) rfl ha₁ ((ha₂.comp hb₁₂).congr E2)

  have hg₁ : Cmp (q₁₃.comp i₂) u' v''' (b₁₃ ≫ e.hom ≫ a₂') := ha₂.comp hb₁₃
  have hg₂ : Cmp (q₁₃.comp i₂) u' v''' (b₂₃ ≫ e.hom ≫ a₂') := (ha₂.comp hb₂₃).congr E3

  have polA₁ : LocIso v''.f ((Scheme.Modules.pullback a₁).obj u'.pol) v''.pol := LocIso.of_iso epol₁
  have polA₂ : LocIso v''.f ((Scheme.Modules.pullback (e.hom ≫ a₂')).obj u'.pol) v''.pol :=
    (LocIso.of_iso (pbComp e.hom a₂' u'.pol ≪≫ (Scheme.Modules.pullback e.hom).mapIso epol₂')).trans hepol

  have hpol₁ : LocIso v'''.f ((Scheme.Modules.pullback (b₁₃ ≫ e.hom ≫ a₂')).obj u'.pol) v'''.pol :=
    (LocIso.of_iso (pbComp b₁₃ (e.hom ≫ a₂') u'.pol)).trans
      ((LocIso.pullback _ b₁₃ hb₁₃.sq.w polA₂).trans (LocIso.of_iso
        ((Scheme.Modules.pullback b₁₃).mapIso epol₁.symm ≪≫ (pbComp b₁₃ a₁ u'.pol).symm ≪≫
          (Scheme.Modules.pullbackCongr hb₁₃a).app u'.pol ≪≫ pbComp b₁₂ a₁ u'.pol ≪≫
          (Scheme.Modules.pullback b₁₂).mapIso epol₁ ≪≫ epol₁₂)))
  have G₂ : (Scheme.Modules.pullback b₂₃).obj v''.pol ≅
      (Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback (e.hom ≫ a₂')).obj u'.pol) :=
    (Scheme.Modules.pullback b₂₃).mapIso epol₁.symm ≪≫ (pbComp b₂₃ a₁ u'.pol).symm ≪≫
      (Scheme.Modules.pullbackCongr hb₂₃a).app u'.pol ≪≫ pbComp b₁₂ (e.hom ≫ a₂') u'.pol
  have L₁ : LocIso v'''.f ((Scheme.Modules.pullback b₂₃).obj ((Scheme.Modules.pullback (e.hom ≫ a₂')).obj u'.pol))
      ((Scheme.Modules.pullback b₂₃).obj v''.pol) :=
    LocIso.pullback _ b₂₃ hb₂₃.sq.w polA₂
  have L₂ : LocIso v'''.f ((Scheme.Modules.pullback b₁₂).obj ((Scheme.Modules.pullback (e.hom ≫ a₂')).obj u'.pol))
      ((Scheme.Modules.pullback b₁₂).obj v''.pol) :=
    LocIso.pullback _ b₁₂ hb₁₂.sq.w polA₂
  have hpol₂ : LocIso v'''.f ((Scheme.Modules.pullback (b₂₃ ≫ e.hom ≫ a₂')).obj u'.pol) v'''.pol :=
    (LocIso.of_iso (pbComp b₂₃ (e.hom ≫ a₂') u'.pol)).trans
      (L₁.trans ((LocIso.of_iso G₂).trans (L₂.trans (LocIso.of_iso epol₁₂))))

  have N3 : b₁₃ ≫ e.hom ≫ a₂' = b₂₃ ≫ e.hom ≫ a₂' :=
    AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally hn (q₁₃.comp i₂) hn'''
      u' v''' _ _ hg₁.sq hg₁.mul hg₁.lev hpol₁ hg₂.sq hg₂.mul hg₂.lev hpol₂

  have hu₁ : (v''.L.one (𝟙 _)).1 ≫ a₁ = Spec.map (CommRingCat.ofHom i₁) ≫ (u'.L.one (𝟙 _)).1 :=
    unit_g u'.L v''.L _ a₁ ha₁.sq ha₁.mul
  have hu₂ : (v''.L.one (𝟙 _)).1 ≫ (e.hom ≫ a₂') = Spec.map (CommRingCat.ofHom i₂) ≫ (u'.L.one (𝟙 _)).1 :=
    unit_g u'.L v''.L _ (e.hom ≫ a₂') ha₂.sq ha₂.mul
  obtain ⟨erig⟩ := hrig
  have triv : ∀ (φ : S' →+* S' ⊗[S] S') (a : v''.A ⟶ u'.A),
      (v''.L.one (𝟙 _)).1 ≫ a = Spec.map (CommRingCat.ofHom φ) ≫ (u'.L.one (𝟙 _)).1 →
      Nonempty ((Scheme.Modules.pullback (v''.L.one (𝟙 _)).1).obj ((Scheme.Modules.pullback a).obj u'.pol) ≅
        SheafOfModules.unit (Spec (CommRingCat.of (S' ⊗[S] S'))).ringCatSheaf) := fun φ a h =>
    ⟨(pbComp _ a u'.pol).symm ≪≫ (Scheme.Modules.pullbackCongr h).app u'.pol ≪≫
      pbComp _ _ u'.pol ≪≫ (Scheme.Modules.pullback _).mapIso erig ≪≫ Scheme.Modules.pullbackUnitIso _⟩

  have hfinal := AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_of_locally_of_pullback_section_trivial
    v''.f (v''.L.one (𝟙 _)).1 (v''.L.one (𝟙 _)).2
    (GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away v''.bundle).2 _ _
    (u'.pol_isInvertible.pullback a₁) (u'.pol_isInvertible.pullback (e.hom ≫ a₂'))
    (triv i₁ a₁ hu₁) (triv i₂ _ hu₂) (polA₁.trans polA₂.symm)
  exact ⟨v'', a₁, e.hom ≫ a₂', ha₁.sq, ha₂.sq, v''', b₁₂, b₁₃, b₂₃, hb₁₂.sq, hb₁₃.sq, hb₂₃.sq,
    ha₁.mul, ha₂.mul, ha₁.lev, ha₂.lev, hb₁₃a.symm, hb₂₃a.symm, N3, hfinal⟩

end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_nerve_of_iso_pullbacks_of_three_le_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_pair_of_pullback_map_eq


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation (core mapIso_congr_nat mapIso_mapIso)
open _root_.AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.Scheme.Modules.pullback_map_conj_eq_trivialization_pair_of_pullback_map_eq
    {B A Y Y₂ T T₂ : Scheme.{u}} (e : B ⟶ A) (ι κ : Y ⟶ A) (ι₂ κ₂ : Y₂ ⟶ A)
    (ε : T ⟶ Y) (p q : T ⟶ B) (hp : ε ≫ ι = p ≫ e) (hq : ε ≫ κ = q ≫ e)
    (ε₂ : T₂ ⟶ Y₂) (p₂ q₂ : T₂ ⟶ B) (hp₂ : ε₂ ≫ ι₂ = p₂ ≫ e) (hq₂ : ε₂ ≫ κ₂ = q₂ ≫ e)
    (j : Y₂ ⟶ Y) (hjι : j ≫ ι = ι₂) (hjκ : j ≫ κ = κ₂)
    (lam : T₂ ⟶ T) (hlam : ε₂ ≫ j = lam ≫ ε) (hlamp : lam ≫ p = p₂) (hlamq : lam ≫ q = q₂)
    (L : A.Modules)
    (hLe : (Scheme.Modules.pullback e).obj L ≅ SheafOfModules.unit B.ringCatSheaf)
    (φ : (Scheme.Modules.pullback ι).obj L ≅ (Scheme.Modules.pullback κ).obj L)
    (hφ : (Scheme.Modules.pullback ε).map φ.hom =
        ((Scheme.Modules.pullbackComp ε ι).app L ≪≫ (Scheme.Modules.pullbackCongr hp).app L ≪≫
            ((Scheme.Modules.pullbackComp p e).app L).symm ≪≫ (Scheme.Modules.pullback p).mapIso hLe ≪≫
            Scheme.Modules.pullbackUnitIso p).hom ≫
        ((Scheme.Modules.pullbackComp ε κ).app L ≪≫ (Scheme.Modules.pullbackCongr hq).app L ≪≫
            ((Scheme.Modules.pullbackComp q e).app L).symm ≪≫ (Scheme.Modules.pullback q).mapIso hLe ≪≫
            Scheme.Modules.pullbackUnitIso q).inv) :
    (Scheme.Modules.pullback ε₂).map
        (((Scheme.Modules.pullbackComp j ι).app L ≪≫ (Scheme.Modules.pullbackCongr hjι).app L).symm ≪≫
          (Scheme.Modules.pullback j).mapIso φ ≪≫
          ((Scheme.Modules.pullbackComp j κ).app L ≪≫ (Scheme.Modules.pullbackCongr hjκ).app L)).hom =
      ((Scheme.Modules.pullbackComp ε₂ ι₂).app L ≪≫ (Scheme.Modules.pullbackCongr hp₂).app L ≪≫
          ((Scheme.Modules.pullbackComp p₂ e).app L).symm ≪≫ (Scheme.Modules.pullback p₂).mapIso hLe ≪≫
          Scheme.Modules.pullbackUnitIso p₂).hom ≫
      ((Scheme.Modules.pullbackComp ε₂ κ₂).app L ≪≫ (Scheme.Modules.pullbackCongr hq₂).app L ≪≫
          ((Scheme.Modules.pullbackComp q₂ e).app L).symm ≪≫ (Scheme.Modules.pullback q₂).mapIso hLe ≪≫
          Scheme.Modules.pullbackUnitIso q₂).inv := by
  subst hjι hjκ hlamp hlamq
  have hφiso : (Scheme.Modules.pullback ε).mapIso φ = FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε ι p hp L hLe ≪≫ (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε κ q hq L hLe).symm :=
    Iso.ext hφ
  have hnat := mapIso_mapIso lam ε φ
  rw [hφiso, Functor.mapIso_trans, Functor.mapIso_symm] at hnat
  have hφ2 : (Scheme.Modules.pullback (lam ≫ ε)).mapIso φ =
      ((pullbackComp lam ε).app ((Scheme.Modules.pullback ι).obj L)).symm ≪≫
        ((Scheme.Modules.pullback lam).mapIso (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε ι p hp L hLe) ≪≫
          ((Scheme.Modules.pullback lam).mapIso (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε κ q hq L hLe)).symm) ≪≫
        (pullbackComp lam ε).app ((Scheme.Modules.pullback κ).obj L) := by
    calc (Scheme.Modules.pullback (lam ≫ ε)).mapIso φ
        = ((pullbackComp lam ε).app ((Scheme.Modules.pullback ι).obj L)).symm ≪≫
            ((pullbackComp lam ε).app ((Scheme.Modules.pullback ι).obj L) ≪≫
              (Scheme.Modules.pullback (lam ≫ ε)).mapIso φ ≪≫
              ((pullbackComp lam ε).app ((Scheme.Modules.pullback κ).obj L)).symm) ≪≫
            (pullbackComp lam ε).app ((Scheme.Modules.pullback κ).obj L) := by simp
      _ = ((pullbackComp lam ε).app ((Scheme.Modules.pullback ι).obj L)).symm ≪≫
            ((Scheme.Modules.pullback lam).mapIso (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε ι p hp L hLe) ≪≫
              ((Scheme.Modules.pullback lam).mapIso (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε κ q hq L hLe)).symm) ≪≫
            (pullbackComp lam ε).app ((Scheme.Modules.pullback κ).obj L) := by rw [← hnat]
  have key : (Scheme.Modules.pullback ε₂).mapIso
        (((Scheme.Modules.pullbackComp j ι).app L ≪≫ (Scheme.Modules.pullbackCongr rfl).app L).symm ≪≫
          (Scheme.Modules.pullback j).mapIso φ ≪≫
          ((Scheme.Modules.pullbackComp j κ).app L ≪≫ (Scheme.Modules.pullbackCongr rfl).app L)) =
      FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε₂ (j ≫ ι) (lam ≫ p) hp₂ L hLe ≪≫ (FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.triv e ε₂ (j ≫ κ) (lam ≫ q) hq₂ L hLe).symm := by
    rw [← core e ι ε p hp ε₂ j lam hlam hp₂ L hLe, ← core e κ ε q hq ε₂ j lam hlam hq₂ L hLe]
    simp only [FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.congr_app_refl, Iso.trans_refl, Functor.comp_obj, Functor.mapIso_trans,
      Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, mapIso_mapIso,
      mapIso_congr_nat hlam, hφ2, Iso.self_symm_id_assoc]
  exact congrArg Iso.hom key
end S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_pair_of_pullback_map_eq
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_iso_pullback_map_eq_of_nonempty_iso


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_map_eq_of_nonempty_iso
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S))
    (e : Spec (CommRingCat.of S) ⟶ A) (he : e ≫ f = 𝟙 _)
    (N₁ N₂ : A.Modules)
    (hN₂ : Nonempty ((Scheme.Modules.pullback e).obj N₂ ≅ SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf))
    (φ₀ : N₁ ≅ N₂) (ν : (Scheme.Modules.pullback e).obj N₁ ≅ (Scheme.Modules.pullback e).obj N₂) :
    ∃ ψ : N₁ ≅ N₂, (Scheme.Modules.pullback e).map ψ.hom = ν.hom := by
  obtain ⟨θ, hθ⟩ := AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_map_hom_eq_of_pullback_section_trivial f e he N₂ hN₂
    (((Scheme.Modules.pullback e).mapIso φ₀).symm ≪≫ ν)
  refine ⟨φ₀ ≪≫ θ, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, hθ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
end S_AlgebraicGeometry_Scheme_Modules_exists_iso_pullback_map_eq_of_nonempty_iso
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_iso_pullback_cocycle_of_rigidified


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace RigidifiedDescentCocycle

p2m_open "AlgebraicGeometry.Scheme.Modules"

noncomputable abbrev triv {B A T Y : Scheme.{u}} (e : B ⟶ A) (ε : T ⟶ Y) (ι : Y ⟶ A) (p : T ⟶ B) (hp : ε ≫ ι = p ≫ e)
    (N : A.Modules) (t : (Scheme.Modules.pullback e).obj N ≅ SheafOfModules.unit B.ringCatSheaf) :
    (Scheme.Modules.pullback ε).obj ((Scheme.Modules.pullback ι).obj N) ≅ SheafOfModules.unit T.ringCatSheaf :=
  (pullbackComp ε ι).app N ≪≫ (pullbackCongr hp).app N ≪≫ ((pullbackComp p e).app N).symm ≪≫
    (Scheme.Modules.pullback p).mapIso t ≪≫ pullbackUnitIso p

theorem triv_congr {B A T Y : Scheme.{u}} (e : B ⟶ A) (ε : T ⟶ Y) {ι ι' : Y ⟶ A} (h : ι = ι') {p p' : T ⟶ B} (hpp : p = p')
    (hp : ε ≫ ι = p ≫ e) (hp' : ε ≫ ι' = p' ≫ e)
    (N : A.Modules) (t : (Scheme.Modules.pullback e).obj N ≅ SheafOfModules.unit B.ringCatSheaf) :
    triv e ε ι p hp N t = (Scheme.Modules.pullback ε).mapIso ((pullbackCongr h).app N) ≪≫ triv e ε ι' p' hp' N t := by
  subst h hpp
  have : (pullbackCongr (rfl : ι = ι)).app N = Iso.refl _ := by ext : 1; simp [pullbackCongr]
  rw [this, Functor.mapIso_refl, Iso.refl_trans]

theorem iso_algebra {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {U₀ U₁ V₁ W₁ U₂ U₃ V₂ W₂ U₄ U₅ V₃ W₃ : C} {I : D}
    (a₁ : U₁ ≅ U₀) (p₁ : V₁ ≅ U₁) (m₁ : V₁ ≅ W₁) (q₁ : W₁ ≅ U₂) (a₂ : U₂ ≅ U₃)
    (p₂ : V₂ ≅ U₃) (m₂ : V₂ ≅ W₂) (q₂ : W₂ ≅ U₄) (a₃ : U₅ ≅ U₄)
    (p₃ : V₃ ≅ U₀) (m₃ : V₃ ≅ W₃) (q₃ : W₃ ≅ U₅)
    (t₀ : F.obj U₀ ≅ I) (t₁ : F.obj U₁ ≅ I) (t₂ : F.obj U₂ ≅ I) (t₃ : F.obj U₃ ≅ I) (t₄ : F.obj U₄ ≅ I)
    (t₅ : F.obj U₅ ≅ I)
    (R₁₂ : F.mapIso (p₁.symm ≪≫ m₁ ≪≫ q₁) = t₁ ≪≫ t₂.symm)
    (R₂₃ : F.mapIso (p₂.symm ≪≫ m₂ ≪≫ q₂) = t₃ ≪≫ t₄.symm)
    (R₁₃ : F.mapIso (p₃.symm ≪≫ m₃ ≪≫ q₃) = t₀ ≪≫ t₅.symm)
    (C₁ : t₁ = F.mapIso a₁ ≪≫ t₀) (C₂ : t₂ = F.mapIso a₂ ≪≫ t₃) (C₃ : t₅ = F.mapIso a₃ ≪≫ t₄) :
    F.mapIso (a₁.symm ≪≫ p₁.symm ≪≫ m₁ ≪≫ q₁ ≪≫ a₂ ≪≫ p₂.symm ≪≫ m₂ ≪≫ q₂ ≪≫ a₃.symm) =
      F.mapIso (p₃.symm ≪≫ m₃ ≪≫ q₃) := by
  subst C₁ C₂ C₃
  ext : 1
  have r12 := congrArg Iso.hom R₁₂
  have r23 := congrArg Iso.hom R₂₃
  have r13 := congrArg Iso.hom R₁₃
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.map_comp, Category.assoc] at r12 r23 r13 ⊢
  rw [reassoc_of% r12, reassoc_of% r23, r13]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id]
  first
    | rfl
    | simp

section coface

variable {S : Type u} [CommRing S] {S' : Type u} [CommRing S'] [Algebra S S']
  {X' X'' X''' : Scheme.{u}} (e' : Spec (CommRingCat.of S') ⟶ X') (a₁ a₂ : X'' ⟶ X')
  (e'' : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ X'') (σL σR : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ Spec (CommRingCat.of S'))
  (hea₁ : e'' ≫ a₁ = σL ≫ e') (hea₂ : e'' ≫ a₂ = σR ≫ e')
  (e''' : Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))) ⟶ X''')
  (L' : X'.Modules) (τ : (Scheme.Modules.pullback e').obj L' ≅ SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf)
  (ψ : (Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')
  (hψ' : (Scheme.Modules.pullback e'').map ψ.hom = (triv e' e'' a₁ σL hea₁ L' τ).hom ≫ (triv e' e'' a₂ σR hea₂ L' τ).inv)

include hψ' in

theorem coface (b : X''' ⟶ X'') (lam : Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))) ⟶ Spec (CommRingCat.of (S' ⊗[S] S')))
    (hlam : e''' ≫ b = lam ≫ e'') (hp₂ : e''' ≫ (b ≫ a₁) = (lam ≫ σL) ≫ e') (hq₂ : e''' ≫ (b ≫ a₂) = (lam ≫ σR) ≫ e') :
    (Scheme.Modules.pullback e''').mapIso
      (((pullbackComp b a₁).app L').symm ≪≫ (Scheme.Modules.pullback b).mapIso ψ ≪≫ (pullbackComp b a₂).app L') =
      triv e' e''' (b ≫ a₁) (lam ≫ σL) hp₂ L' τ ≪≫ (triv e' e''' (b ≫ a₂) (lam ≫ σR) hq₂ L' τ).symm := by
  have := AlgebraicGeometry.Scheme.Modules.pullback_map_conj_eq_trivialization_pair_of_pullback_map_eq
    e' a₁ a₂ (b ≫ a₁) (b ≫ a₂) e'' σL σR hea₁ hea₂ e''' (lam ≫ σL) (lam ≫ σR) hp₂ hq₂ b rfl rfl lam hlam rfl rfl L' τ ψ hψ'
  simp only [FermatProofs.S_AlgebraicGeometry_Scheme_Modules_pullback_map_conj_eq_trivialization_of_pullback_map_eq_trivialization.TrivializationConjugation.congr_app_refl, Iso.trans_refl] at this
  exact Iso.ext this

end coface

end RigidifiedDescentCocycle

open RigidifiedDescentCocycle _root_.AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_cocycle_of_rigidified
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of S')) (e' : Spec (CommRingCat.of S') ⟶ X') (he' : e' ≫ f' = 𝟙 _)
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L')
    (hrig : Nonempty ((Scheme.Modules.pullback e').obj L' ≅ SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf))
    (X'' : Scheme.{u}) (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S')))
    (hΓ'' : Function.Surjective (f''.appTop).hom)
    (a₁ a₂ : X'' ⟶ X')
    (ha₁ : IsPullback a₁ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : IsPullback a₂ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (X''' : Scheme.{u}) (f''' : X''' ⟶ Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))))
    (hΓ''' : Function.Surjective (f'''.appTop).hom)
    (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (hb₁₂ : IsPullback b₁₂ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₁₃ : IsPullback b₁₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₂₃ : IsPullback b₂₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)))
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)
    (e'' : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ X'') (he'' : e'' ≫ f'' = 𝟙 _)
    (hea₁ : e'' ≫ a₁ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e')
    (hea₂ : e'' ≫ a₂ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e')
    (hL'' : Nonempty ((Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')) :
    ∃ ψ : (Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L',

      ((Scheme.Modules.pullbackCongr h₁).app L').symm ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₂).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₂ a₂).app L') ≪≫
          ((Scheme.Modules.pullbackCongr h₂).app L') ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₂₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₂₃ a₂).app L') ≪≫ ((Scheme.Modules.pullbackCongr h₃).app L').symm
        = ((Scheme.Modules.pullbackComp b₁₃ a₁).app L').symm ≪≫ (Scheme.Modules.pullback b₁₃).mapIso ψ ≪≫ ((Scheme.Modules.pullbackComp b₁₃ a₂).app L') := by

  let σL : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ Spec (CommRingCat.of S') :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)
  let σR : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ Spec (CommRingCat.of S') :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)
  let σ₁₂ : Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))) ⟶ Spec (CommRingCat.of (S' ⊗[S] S')) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)
  let σ₁₃ : Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))) ⟶ Spec (CommRingCat.of (S' ⊗[S] S')) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)
  let σ₂₃ : Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))) ⟶ Spec (CommRingCat.of (S' ⊗[S] S')) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)

  have id₁ : σ₁₂ ≫ σL = σ₁₃ ≫ σL := by
    simp only [σ₁₂, σ₁₃, σL, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have id₂ : σ₁₂ ≫ σR = σ₂₃ ≫ σL := by
    simp only [σ₁₂, σ₂₃, σL, σR, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have id₃ : σ₁₃ ≫ σR = σ₂₃ ≫ σR := by
    simp only [σ₁₃, σ₂₃, σR, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  obtain ⟨τ⟩ := hrig
  obtain ⟨φ₀⟩ := hL''

  let T₁ := triv e' e'' a₁ σL hea₁ L' τ
  let T₂ := triv e' e'' a₂ σR hea₂ L' τ

  obtain ⟨ψ, hψ⟩ := AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_map_eq_of_nonempty_iso f'' e'' he'' _ _ ⟨T₂⟩ φ₀
    (T₁ ≪≫ T₂.symm)
  refine ⟨ψ, ?_⟩
  have hψ' : (Scheme.Modules.pullback e'').map ψ.hom = T₁.hom ≫ T₂.inv := by rw [hψ]; rfl

  let e''' : Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))) ⟶ X''' :=
    hb₁₂.lift (σ₁₂ ≫ e'') (𝟙 _) (by rw [Category.assoc, he'', Category.comp_id, Category.id_comp])
  have he₁₂ : e''' ≫ b₁₂ = σ₁₂ ≫ e'' := hb₁₂.lift_fst _ _ _
  have hef : e''' ≫ f''' = 𝟙 _ := hb₁₂.lift_snd _ _ _
  have he₁₃ : e''' ≫ b₁₃ = σ₁₃ ≫ e'' := by
    apply ha₁.hom_ext
    · rw [Category.assoc, ← h₁, ← Category.assoc, he₁₂, Category.assoc, hea₁, Category.assoc, hea₁,
        ← Category.assoc, ← Category.assoc, id₁]
    · rw [Category.assoc, hb₁₃.w, ← Category.assoc, hef, Category.id_comp, Category.assoc, he'', Category.comp_id]
  have he₂₃ : e''' ≫ b₂₃ = σ₂₃ ≫ e'' := by
    apply ha₁.hom_ext
    · rw [Category.assoc, ← h₂, ← Category.assoc, he₁₂, Category.assoc, hea₂, Category.assoc, hea₁,
        ← Category.assoc, ← Category.assoc, id₂]
    · rw [Category.assoc, hb₂₃.w, ← Category.assoc, hef, Category.id_comp, Category.assoc, he'', Category.comp_id]

  have hp₁₂ : e''' ≫ b₁₂ ≫ a₁ = (σ₁₂ ≫ σL) ≫ e' := by rw [← Category.assoc, he₁₂, Category.assoc, hea₁, Category.assoc]
  have hq₁₂ : e''' ≫ b₁₂ ≫ a₂ = (σ₁₂ ≫ σR) ≫ e' := by rw [← Category.assoc, he₁₂, Category.assoc, hea₂, Category.assoc]
  have hp₁₃ : e''' ≫ b₁₃ ≫ a₁ = (σ₁₃ ≫ σL) ≫ e' := by rw [← Category.assoc, he₁₃, Category.assoc, hea₁, Category.assoc]
  have hq₁₃ : e''' ≫ b₁₃ ≫ a₂ = (σ₁₃ ≫ σR) ≫ e' := by rw [← Category.assoc, he₁₃, Category.assoc, hea₂, Category.assoc]
  have hp₂₃ : e''' ≫ b₂₃ ≫ a₁ = (σ₂₃ ≫ σL) ≫ e' := by rw [← Category.assoc, he₂₃, Category.assoc, hea₁, Category.assoc]
  have hq₂₃ : e''' ≫ b₂₃ ≫ a₂ = (σ₂₃ ≫ σR) ≫ e' := by rw [← Category.assoc, he₂₃, Category.assoc, hea₂, Category.assoc]

  have R₁₂ := coface e' a₁ a₂ e'' σL σR hea₁ hea₂ e''' L' τ ψ hψ' b₁₂ σ₁₂ he₁₂ hp₁₂ hq₁₂
  have R₁₃ := coface e' a₁ a₂ e'' σL σR hea₁ hea₂ e''' L' τ ψ hψ' b₁₃ σ₁₃ he₁₃ hp₁₃ hq₁₃
  have R₂₃ := coface e' a₁ a₂ e'' σL σR hea₁ hea₂ e''' L' τ ψ hψ' b₂₃ σ₂₃ he₂₃ hp₂₃ hq₂₃

  have C₁ := triv_congr e' e''' h₁ id₁ hp₁₂ hp₁₃ L' τ
  have C₂ := triv_congr e' e''' h₂ id₂ hq₁₂ hp₂₃ L' τ
  have C₃ := triv_congr e' e''' h₃ id₃ hq₁₃ hq₂₃ L' τ

  apply AlgebraicGeometry.Scheme.Modules.IsInvertible.iso_eq_of_pullback_section_map_eq_of_surjective_appTop
    f''' e''' hef hΓ''' _ _ (hL'.pullback (b₁₃ ≫ a₁))
  have key := iso_algebra (Scheme.Modules.pullback e''')
    (a₁ := (pullbackCongr h₁).app L') (p₁ := (pullbackComp b₁₂ a₁).app L') (m₁ := (Scheme.Modules.pullback b₁₂).mapIso ψ)
    (q₁ := (pullbackComp b₁₂ a₂).app L') (a₂ := (pullbackCongr h₂).app L')
    (p₂ := (pullbackComp b₂₃ a₁).app L') (m₂ := (Scheme.Modules.pullback b₂₃).mapIso ψ) (q₂ := (pullbackComp b₂₃ a₂).app L')
    (a₃ := (pullbackCongr h₃).app L')
    (p₃ := (pullbackComp b₁₃ a₁).app L') (m₃ := (Scheme.Modules.pullback b₁₃).mapIso ψ) (q₃ := (pullbackComp b₁₃ a₂).app L')
    (t₀ := triv e' e''' (b₁₃ ≫ a₁) (σ₁₃ ≫ σL) hp₁₃ L' τ) (t₁ := triv e' e''' (b₁₂ ≫ a₁) (σ₁₂ ≫ σL) hp₁₂ L' τ)
    (t₂ := triv e' e''' (b₁₂ ≫ a₂) (σ₁₂ ≫ σR) hq₁₂ L' τ) (t₃ := triv e' e''' (b₂₃ ≫ a₁) (σ₂₃ ≫ σL) hp₂₃ L' τ)
    (t₄ := triv e' e''' (b₂₃ ≫ a₂) (σ₂₃ ≫ σR) hq₂₃ L' τ) (t₅ := triv e' e''' (b₁₃ ≫ a₂) (σ₁₃ ≫ σR) hq₁₃ L' τ)
    R₁₂ R₂₃ R₁₃ C₁ C₂ C₃
  exact congrArg Iso.hom key
end S_AlgebraicGeometry_Scheme_Modules_exists_iso_pullback_cocycle_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_rigidified


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem _root_.AlgebraicGeometry.exists_descent_of_faithfullyFlat_of_rigidified
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']

    (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of S')) (e' : Spec (CommRingCat.of S') ⟶ X') (he' : e' ≫ f' = 𝟙 _)
    (hΓ' : Function.Surjective (f'.appTop).hom)
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L') (hva : Scheme.Modules.ClosedImmersionBySections L' f')

    (hrig : Nonempty ((Scheme.Modules.pullback e').obj L' ≅ SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf))

    (X'' : Scheme.{u}) (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S')))
    (hΓ'' : Function.Surjective (f''.appTop).hom)
    (a₁ a₂ : X'' ⟶ X')
    (ha₁ : IsPullback a₁ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : IsPullback a₂ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))

    (X''' : Scheme.{u}) (f''' : X''' ⟶ Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))))
    (hΓ''' : Function.Surjective (f'''.appTop).hom)
    (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (hb₁₂ : IsPullback b₁₂ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₁₃ : IsPullback b₁₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₂₃ : IsPullback b₂₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)))
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)

    (e'' : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ X'') (he'' : e'' ≫ f'' = 𝟙 _)
    (hea₁ : e'' ≫ a₁ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e')
    (hea₂ : e'' ≫ a₂ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e')

    (hL'' : Nonempty ((Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of S)) (c : X' ⟶ X)
      (_ : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S')))),
      a₁ ≫ c = a₂ ≫ c ∧
      ∃ (L : X.Modules), Scheme.Modules.IsInvertible L ∧
        Nonempty ((Scheme.Modules.pullback c).obj L ≅ L') := by
  obtain ⟨ψ, hψ⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_cocycle_of_rigidified S' X' f' e' he' L' hL' hrig X'' f'' hΓ'' a₁ a₂ ha₁ ha₂ X''' f''' hΓ'''
      b₁₂ b₁₃ b₂₃ hb₁₂ hb₁₃ hb₂₃ h₁ h₂ h₃ e'' he'' hea₁ hea₂ hL''
  exact AlgebraicGeometry.exists_descent_of_faithfullyFlat_of_cocycle S' X' f' L' hL' hva X'' f'' a₁ a₂ ha₁ ha₂ X''' f''' b₁₂ b₁₃ b₂₃ hb₁₂ hb₁₃ hb₂₃
    h₁ h₂ h₃ ψ hψ
end S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iSup_eq_top_bijective_smul_of_span_pullback_of_surjective


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem _root_.AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_iSup_eq_top_bijective_smul_of_span_pullback_of_surjective
    {X X' : Scheme.{u}} (c : X' ⟶ X) [Surjective c]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) {N : ℕ} (σ : Fin (N + 1) → Γ(L, ⊤))

    (σ' : Fin (N + 1) → Γ((Scheme.Modules.pullback c).obj L, ⊤))
    (hσ' : ∀ l, σ' l = (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app L).app ⊤) (σ l))
    {M : ℕ} (ρ : Fin (M + 1) → Γ((Scheme.Modules.pullback c).obj L, ⊤))
    (U' : Fin (M + 1) → X'.Opens) (hU' : iSup U' = ⊤)
    (hframe' : ∀ (j : Fin (M + 1)) (V' : X'.Opens), V' ≤ U' j →
      Function.Bijective fun g : Γ(X', V') =>
        g • (((Scheme.Modules.pullback c).obj L).presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (ρ j) :
          Γ((Scheme.Modules.pullback c).obj L, V')))
    (hspan : ∀ j : Fin (M + 1), ∃ a : Fin (N + 1) → Γ(X', ⊤), ρ j = ∑ l, a l • σ' l) :
    ∃ U : Fin (N + 1) → X.Opens, iSup U = ⊤ ∧
      ∀ (l : Fin (N + 1)) (V : X.Opens), V ≤ U l →
        Function.Bijective fun g : Γ(X, V) => g • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ l) : Γ(L, V)) := by
  classical

  have hpt : ∀ x : X, ∃ (l : Fin (N + 1)) (U : X.Opens), x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective fun g : Γ(X, V) => g • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ l) : Γ(L, V)) := by
    intro x
    obtain ⟨x', hx'⟩ := c.surjective x
    have hx'top : x' ∈ (⊤ : X'.Opens) := trivial
    rw [← hU'] at hx'top
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'top
    obtain ⟨a, ha⟩ := hspan j
    obtain ⟨l, U'', hxU'', hfr⟩ :=
      AlgebraicGeometry.Scheme.Modules.exists_frame_of_frame_sum_smul ((Scheme.Modules.pullback c).obj L) a σ' x'
        ⟨U' j, hj, fun V' hV' => by
          have h := hframe' j V' hV'
          rw [ha] at h
          exact h⟩
    obtain ⟨U, hxU, hU⟩ :=
      AlgebraicGeometry.Scheme.Modules.exists_frame_of_frame_pullback c L hL (σ l) x'
        ⟨U'', hxU'', fun V' hV' => by
          have h := hfr V' hV'
          rw [hσ' l] at h
          exact h⟩
    refine ⟨l, U, ?_, hU⟩
    rw [← hx']
    exact hxU

  let good : Fin (N + 1) → Set X.Opens := fun l =>
    {W | ∀ V : X.Opens, V ≤ W →
      Function.Bijective fun g : Γ(X, V) => g • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (σ l) : Γ(L, V))}
  refine ⟨fun l => sSup (good l), ?_, ?_⟩
  · refine le_antisymm le_top fun x _ => ?_
    obtain ⟨l, U, hxU, hU⟩ := hpt x
    have hle : U ≤ sSup (good l) := le_sSup (show U ∈ good l from hU)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨l, hle hxU⟩
  · intro l V hV
    apply AlgebraicGeometry.Scheme.Modules.bijective_smul_of_forall_exists_bijective_smul L (σ l) V
    intro x hx
    obtain ⟨W, hW, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp (hV hx)
    exact ⟨W, hxW, hW⟩
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iSup_eq_top_bijective_smul_of_span_pullback_of_surjective
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_isPullback_toProj_of_faithfullyFlat


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.AlgebraicGeometry.Scheme.Modules.exists_projPresentation_isPullback_toProj_of_faithfullyFlat
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) [QuasiCompact f] [IsSeparated f]
    (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L')
    {M : ℕ} (𝔔 : Scheme.Modules.ProjPresentation L' f' M) :
    ∃ (N : ℕ) (𝔓 : Scheme.Modules.ProjPresentation L f N) (𝔓' : Scheme.Modules.ProjPresentation L' f' N),
      IsPullback c 𝔓'.toProj 𝔓.toProj (ProjSpace.map S S' N) ∧
      ∀ j : Fin (M + 1), ∃ a : Fin (N + 1) → S',
        𝔔.σ j = ∑ l, ((f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S')).inv.hom (a l))) • 𝔓'.σ l := by
  classical

  let iS : Algebra S Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom.toAlgebra
  let iSL : Module S Γ(L, ⊤) := Module.compHom _ (algebraMap S Γ(X, ⊤))
  let iS' : Algebra S' Γ(X', ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appTop).hom.toAlgebra
  let iS'L : Module S' Γ((Scheme.Modules.pullback c).obj L, ⊤) := Module.compHom _ (algebraMap S' Γ(X', ⊤))

  obtain ⟨𝔔₀, hQ₀t, hQ₀σ⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso 𝔔 e.symm

  obtain ⟨β, hβ⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_tensorProduct_linearEquiv_sections_pullback_of_flat S' f f' c hc L hL

  have hdec : ∀ j : Fin (M + 1), ∃ T : Finset (S' × Γ(L, ⊤)), β.symm (𝔔₀.σ j) = ∑ i ∈ T, i.1 ⊗ₜ[S] i.2 :=
    fun j => TensorProduct.exists_finset _
  choose T hT using hdec

  let N : ℕ := Fintype.card (Σ j : Fin (M + 1), ↥(T j))
  have hcard : Fintype.card (Option (Σ j : Fin (M + 1), ↥(T j))) = N + 1 := by rw [Fintype.card_option]
  let eI : Option (Σ j : Fin (M + 1), ↥(T j)) ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hcard
  let σfun : Option (Σ j : Fin (M + 1), ↥(T j)) → Γ(L, ⊤) := fun o => match o with
    | none => 0
    | some x => x.2.1.2
  let coef : Fin (M + 1) → Option (Σ j : Fin (M + 1), ↥(T j)) → S' := fun j o => match o with
    | none => 0
    | some x => if x.1 = j then x.2.1.1 else 0
  let σ : Fin (N + 1) → Γ(L, ⊤) := fun l => σfun (eI.symm l)
  let a : Fin (M + 1) → Fin (N + 1) → S' := fun j l => coef j (eI.symm l)

  have key : ∀ (Rs V : Type u) [Semiring Rs] [AddCommMonoid V] [Module Rs V] (φ : S' → Rs) (hφ : φ 0 = 0)
      (ψ : Γ(L, ⊤) → V) (j : Fin (M + 1)),
      ∑ l : Fin (N + 1), φ (a j l) • ψ (σ l) = ∑ i ∈ T j, φ i.1 • ψ i.2 := by
    intro Rs V _ _ _ φ hφ ψ j
    have h1 : ∑ l : Fin (N + 1), φ (a j l) • ψ (σ l) = ∑ o : Option (Σ j : Fin (M + 1), ↥(T j)), φ (coef j o) • ψ (σfun o) := by
      rw [← Equiv.sum_comp eI.symm]
    rw [h1, Fintype.sum_option]
    have h0 : φ (coef j none) • ψ (σfun none) = 0 := by
      show φ 0 • ψ 0 = 0
      rw [hφ, zero_smul]
    rw [h0, zero_add]
    have h2 : ∀ x : (Σ j : Fin (M + 1), ↥(T j)), φ (coef j (some x)) • ψ (σfun (some x)) = if x.1 = j then φ x.2.1.1 • ψ x.2.1.2 else 0 := by
      intro x
      show φ (if x.1 = j then x.2.1.1 else 0) • ψ x.2.1.2 = _
      split_ifs
      · rfl
      · rw [hφ, zero_smul]
    simp_rw [h2]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_coe_sort (T j) (fun i => φ i.1 • ψ i.2)

  let σ' : Fin (N + 1) → Γ((Scheme.Modules.pullback c).obj L, ⊤) := fun l => β ((1 : S') ⊗ₜ[S] σ l)
  have hσ' : ∀ l, σ' l = (((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app L).app ⊤) (σ l) := fun l => hβ (σ l)
  have hρ : ∀ j : Fin (M + 1), 𝔔₀.σ j = ∑ l, (algebraMap S' (X'.presheaf.obj (Opposite.op ⊤)) (a j l)) • σ' l := by
    intro j
    rw [key _ _ (algebraMap S' (X'.presheaf.obj (Opposite.op ⊤))) (map_zero _) (fun m => β ((1 : S') ⊗ₜ[S] m)) j]
    have h1 : 𝔔₀.σ j = β (β.symm (𝔔₀.σ j)) := (β.apply_symm_apply _).symm
    rw [h1, hT j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : i.1 ⊗ₜ[S] i.2 = i.1 • ((1 : S') ⊗ₜ[S] i.2) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h2, LinearEquiv.map_smul]
    rfl

  let U' : Fin (M + 1) → X'.Opens := fun j =>
    𝔔₀.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) S') (MvPolynomial.X j)
  have hU' : iSup U' = ⊤ := by
    have h : ⨆ i : Fin (M + 1), Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) S')
        (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top _ (fun i => MvPolynomial.X i) (ProjSpace.irrelevant_le_span_X S' M)
    refine le_antisymm le_top fun y _ => ?_
    have hy : 𝔔₀.toProj.base y ∈ (⊤ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) S')).Opens) := trivial
    rw [← h] at hy
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

  have : Surjective c := by
    have hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap S S'))) :=
      ⟨by rw [Spec.map_base]; exact PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
    exact MorphismProperty.of_isPullback (P := @Surjective) hc.flip hs
  obtain ⟨U, hU, hframe⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_iSup_eq_top_bijective_smul_of_span_pullback_of_surjective
      c L hL σ σ' hσ' 𝔔₀.σ U' hU' (fun j V' hV' => 𝔔₀.frame j V' hV') (fun j => ⟨fun l => algebraMap S' (X'.presheaf.obj (Opposite.op ⊤)) (a j l), hρ j⟩)

  obtain ⟨𝔓, h𝔓σ, -⟩ := AlgebraicGeometry.Scheme.Modules.exists_projPresentation_of_iSup_eq_top f L N σ U hU hframe
  obtain ⟨𝔓'₀, hσ'₀, -, hsq₀⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback hc 𝔓
  obtain ⟨𝔓', htp, hσ'e⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_of_iso 𝔓'₀ e
  refine ⟨N, 𝔓, 𝔓', by rw [htp]; exact hsq₀, fun j => ⟨a j, ?_⟩⟩

  have hQσ : 𝔔.σ j = (e.hom.app ⊤) (𝔔₀.σ j) := by
    rw [hQ₀σ j]
    change 𝔔.σ j = ((e.symm.hom ≫ e.hom).app ⊤) (𝔔.σ j)
    rw [Iso.symm_hom, Iso.inv_hom_id]
    rfl
  have hPσ : ∀ l, 𝔓'.σ l = (e.hom.app ⊤) (σ' l) := by
    intro l; rw [hσ'e l, hσ'₀ l, h𝔓σ, hσ' l]
  rw [hQσ, hρ j, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Scheme.Modules.Hom.app_smul, hPσ l]
  congr 1
  show ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appTop).hom (a j l) = (f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S')).inv.hom (a j l))
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl
end S_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_isPullback_toProj_of_faithfullyFlat
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_isClosedImmersion_of_isPullback_of_faithfullyFlat


universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MorphismProperty"
open scoped TensorProduct

namespace ClosedImmersionFlatDescent

scoped instance descendsAlong_isClosedImmersion_surjective_inf_flat_inf_quasicompact :
    DescendsAlong @IsClosedImmersion (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  apply IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  intro R S Y φ g h hfst
  have := hfst

  have : IsAffine Y :=
    have : UniversallyInjective g :=
      of_pullback_fst_of_descendsAlong (P := @UniversallyInjective) (f := Spec.map φ)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨h, inferInstance⟩ inferInstance
    have : UniversallyClosed g :=
      of_pullback_fst_of_descendsAlong (P := @UniversallyClosed) (f := Spec.map φ)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨h, inferInstance⟩ inferInstance
    have hce : Topology.IsClosedEmbedding g.base :=
      .of_continuous_injective_isClosedMap g.continuous g.injective g.isClosedMap
    have : IsAffineHom g := isAffineHom_of_isInducing g hce.isInducing hce.isClosed_range
    isAffine_of_isAffineHom g

  let g₀ : Spec Γ(Y, ⊤) ⟶ Spec R := Y.isoSpec.inv ≫ g
  have hg : g = Y.isoSpec.hom ≫ g₀ := by simp [g₀]
  have hfst₀ : IsClosedImmersion (pullback.fst (Spec.map φ) g₀) := by
    have heq : pullback.fst (Spec.map φ) (Y.isoSpec.inv ≫ g) =
      pullback.map _ _ _ _ (𝟙 _) (Y.isoSpec.inv) (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (Spec.map φ) g := (pullback.lift_fst _ _ _).symm
    change IsClosedImmersion (pullback.fst (Spec.map φ) (Y.isoSpec.inv ≫ g))
    rw [heq, cancel_left_of_respectsIso @IsClosedImmersion]
    exact hfst
  rw [hg, cancel_left_of_respectsIso @IsClosedImmersion]
  refine of_pullback_fst_Spec_of_codescendsAlong (P := @IsClosedImmersion)
      (Q' := RingHom.FaithfullyFlat) (Q := fun f ↦ Function.Surjective f) (P' := @Surjective ⊓ @Flat)
      RingHom.FaithfullyFlat.codescendsAlong_surjective ?_ ?_ h hfst₀
  · intro _ _ f hf
    rwa [← flat_and_surjective_SpecMap_iff, and_comm]
  · intro _ _ f
    exact HasAffineProperty.SpecMap_iff_of_affineAnd (P := @IsClosedImmersion) (Q := fun f ↦ Function.Surjective f)
      inferInstance RingHom.surjective_respectsIso f

end ClosedImmersionFlatDescent
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_isClosedImmersion_of_isPullback_of_faithfullyFlat.ClosedImmersionFlatDescent"

theorem _root_.AlgebraicGeometry.isClosedImmersion_of_isPullback_of_faithfullyFlat
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X Y X' Y' : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of S)) (g' : Y' ⟶ Spec (CommRingCat.of S')) (cY : Y' ⟶ Y)
    (hY : IsPullback cY g' g (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (i : X ⟶ Y) (i' : X' ⟶ Y') (cX : X' ⟶ X) (hX : IsPullback cX i' i cY)
    (h : IsClosedImmersion i') :
    IsClosedImmersion i := by
  have hff : (CommRingCat.ofHom (algebraMap S S')).hom.FaithfullyFlat := by
    rw [CommRingCat.hom_ofHom, RingHom.faithfullyFlat_algebraMap_iff]; infer_instance
  have hfs := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap S S'))).2 hff
  have hq : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := ⟨⟨hfs.2, hfs.1⟩, inferInstance⟩
  have hcY : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) cY :=
    MorphismProperty.of_isPullback (P := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hY.flip hq
  exact of_isPullback_of_descendsAlong (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hX.flip hcY h
end S_AlgebraicGeometry_isClosedImmersion_of_isPullback_of_faithfullyFlat
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_closedImmersionBySections_of_faithfullyFlat_of_isPullback


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.AlgebraicGeometry.Scheme.Modules.closedImmersionBySections_of_faithfullyFlat_of_isPullback
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules)
    (hcL : Nonempty ((Scheme.Modules.pullback c).obj L ≅ L'))
    (hva : Scheme.Modules.ClosedImmersionBySections L' f') :
    Scheme.Modules.ClosedImmersionBySections L f := by
  obtain ⟨M, 𝔔, hQ⟩ := hva
  obtain ⟨e⟩ := hcL

  have : IsClosedImmersion 𝔔.toProj := hQ
  have hf' : f' = 𝔔.toProj ≫ ProjSpace.π S' M := 𝔔.toProj_π.symm
  have : QuasiCompact f' := by rw [hf']; infer_instance
  have : IsSeparated f' := by rw [hf']; infer_instance

  obtain ⟨hqc, hsep⟩ := AlgebraicGeometry.quasiCompact_and_isSeparated_of_isPullback_of_faithfullyFlat S' f f' c hc
  have := hqc
  have := hsep

  obtain ⟨N, 𝔓, 𝔓', hsq, hspan⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_projPresentation_isPullback_toProj_of_faithfullyFlat S' f f' c hc L hL L' e 𝔔

  have hP' : IsClosedImmersion 𝔓'.toProj :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.isClosedImmersion_toProj_of_forall_exists_eq_sum_smul 𝔔 𝔓' hspan hQ

  exact ⟨N, 𝔓, AlgebraicGeometry.isClosedImmersion_of_isPullback_of_faithfullyFlat S' (ProjSpace.π S N) (ProjSpace.π S' N)
    (ProjSpace.map S S' N) (ProjSpace.isPullback_map S S' N) 𝔓.toProj 𝔓'.toProj c hsq hP'⟩
end S_AlgebraicGeometry_Scheme_Modules_closedImmersionBySections_of_faithfullyFlat_of_isPullback
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_closedImmersionBySections_of_rigidified


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem _root_.AlgebraicGeometry.exists_descent_of_faithfullyFlat_of_closedImmersionBySections_of_rigidified
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']

    (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of S')) (e' : Spec (CommRingCat.of S') ⟶ X') (he' : e' ≫ f' = 𝟙 _)
    (hΓ' : Function.Surjective (f'.appTop).hom)
    (L' : X'.Modules) (hL' : Scheme.Modules.IsInvertible L') (hva : Scheme.Modules.ClosedImmersionBySections L' f')

    (hrig : Nonempty ((Scheme.Modules.pullback e').obj L' ≅ SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf))

    (X'' : Scheme.{u}) (f'' : X'' ⟶ Spec (CommRingCat.of (S' ⊗[S] S')))
    (hΓ'' : Function.Surjective (f''.appTop).hom)
    (a₁ a₂ : X'' ⟶ X')
    (ha₁ : IsPullback a₁ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom)))
    (ha₂ : IsPullback a₂ f'' f' (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom)))

    (X''' : Scheme.{u}) (f''' : X''' ⟶ Spec (CommRingCat.of (S' ⊗[S] (S' ⊗[S] S'))))
    (hΓ''' : Function.Surjective (f'''.appTop).hom)
    (b₁₂ b₁₃ b₂₃ : X''' ⟶ X'')
    (hb₁₂ : IsPullback b₁₂ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₁₃ : IsPullback b₁₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S') (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S')).toRingHom)))
    (hb₂₃ : IsPullback b₂₃ f''' f'' (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S' ⊗[S] S' →ₐ[S] S' ⊗[S] (S' ⊗[S] S')).toRingHom)))
    (h₁ : b₁₂ ≫ a₁ = b₁₃ ≫ a₁) (h₂ : b₁₂ ≫ a₂ = b₂₃ ≫ a₁) (h₃ : b₁₃ ≫ a₂ = b₂₃ ≫ a₂)

    (e'' : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ X'') (he'' : e'' ≫ f'' = 𝟙 _)
    (hea₁ : e'' ≫ a₁ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e')
    (hea₂ : e'' ≫ a₂ = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom) ≫ e')

    (hL'' : Nonempty ((Scheme.Modules.pullback a₁).obj L' ≅ (Scheme.Modules.pullback a₂).obj L')) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of S)) (c : X' ⟶ X)
      (_ : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S')))),
      a₁ ≫ c = a₂ ≫ c ∧
      ∃ (L : X.Modules), Scheme.Modules.IsInvertible L ∧ Scheme.Modules.ClosedImmersionBySections L f ∧
        Nonempty ((Scheme.Modules.pullback c).obj L ≅ L') := by
  obtain ⟨X, f, c, hc, hca, L, hL, hcL⟩ :=
    AlgebraicGeometry.exists_descent_of_faithfullyFlat_of_rigidified S' X' f' e' he' hΓ' L' hL' hva hrig X'' f'' hΓ'' a₁ a₂ ha₁ ha₂ X''' f''' hΓ'''
      b₁₂ b₁₃ b₂₃ hb₁₂ hb₁₃ hb₂₃ h₁ h₂ h₃ e'' he'' hea₁ hea₂ hL''
  exact ⟨X, f, c, hc, hca, L, hL,
    AlgebraicGeometry.Scheme.Modules.closedImmersionBySections_of_faithfullyFlat_of_isPullback S' f f' c hc L hL L' hcL hva, hcL⟩
end S_AlgebraicGeometry_exists_descent_of_faithfullyFlat_of_closedImmersionBySections_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_descent_and_iso_of_faithfullyFlat_of_three_le_of_rigidified


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_descent_and_iso_of_faithfullyFlat_of_three_le_of_rigidified
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u' : PolarisedAbelianScheme g d n S')

    (hrig : Nonempty ((Scheme.Modules.pullback (u'.L.one (𝟙 _)).1).obj u'.pol ≅ SheafOfModules.unit (Spec (CommRingCat.of S')).ringCatSheaf))
    (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
          (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
          (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) :
    (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
    (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
        PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨v'', a₁, a₂, ha₁, ha₂, v''', b₁₂, b₁₃, b₂₃, hb₁₂, hb₁₃, hb₂₃, fst_map_mul, snd_map_mul, ha₁P, ha₂P, h₁, h₂, h₃, polarization_condition⟩ :=
      AlgebraicGeometry.PolarisedAbelianScheme.exists_nerve_of_iso_pullbacks_of_three_le_of_rigidified hn hn' S' u' hrig hdesc
    have hΓ' := (GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away u'.bundle).1
    have hΓ'' := (GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away v''.bundle).1
    have hΓ''' := (GoodReductionJacobian.AbelianSchemePropertyBundle.surjective_appTop_and_pullback_snd_away v'''.bundle).1
    have hea₁ := AlgebraicGeometry.PolarisedAbelianScheme.one_comp_eq_specMap_comp_one_of_mul _ u' v'' a₁ ha₁ fst_map_mul
    have hea₂ := AlgebraicGeometry.PolarisedAbelianScheme.one_comp_eq_specMap_comp_one_of_mul _ u' v'' a₂ ha₂ snd_map_mul
    obtain ⟨X, f, c, hc, hca, L, hL, hLva, hcL⟩ :=
      AlgebraicGeometry.exists_descent_of_faithfullyFlat_of_closedImmersionBySections_of_rigidified S' u'.A u'.f (u'.L.one (𝟙 _)).1 (u'.L.one (𝟙 _)).2
        hΓ' u'.pol u'.pol_isInvertible u'.pol_veryAmple hrig v''.A v''.f hΓ'' a₁ a₂ ha₁ ha₂ v'''.A v'''.f hΓ''' b₁₂ b₁₃ b₂₃ hb₁₂ hb₁₃ hb₂₃ h₁ h₂ h₃
        (v''.L.one (𝟙 _)).1 (v''.L.one (𝟙 _)).2 hea₁ hea₂ polarization_condition
    obtain ⟨u, -, hu⟩ :=
      AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback_of_descent_of_faithfullyFlat S' u' v'' a₁ a₂ ha₁ ha₂ fst_map_mul snd_map_mul ha₁P ha₂P
        X f c hc hca L hL hLva hcL
    exact ⟨u, fun v hv => AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback (algebraMap S S') u v u' hv hu⟩
  · intro u₁ u₂ v₁ v₂ h₁ h₂ h
    exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le hn hn' S' u₁ u₂ v₁ v₂ h₁ h₂ h
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_descent_and_iso_of_faithfullyFlat_of_three_le_of_rigidified
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_descent_and_iso_of_faithfullyFlat_of_three_le_type0


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_descent_and_iso_of_faithfullyFlat_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    (u' : PolarisedAbelianScheme g d n S')
    (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
          (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
          (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) :
    (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
    (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
        PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
        PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂) := by
  classical
  have hnS' : IsUnit ((n : ℕ) : S') := by simpa using hn'.map (algebraMap S S')
  refine ⟨?_, ?_⟩
  ·

    have hInvariantUnderN : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (u'.L.one (𝟙 _)).1).obj u'.pol) :=
      u'.pol_isInvertible.pullback _
    obtain ⟨k, r, hspan, -, hff₁, hNtriv⟩ :=
      AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_finite_away_cover_trivial _ hInvariantUnderN
    let S'₁ : Type := ∀ i : Fin k, Localization.Away (r i)
    let : Module.FaithfullyFlat S' S'₁ := hff₁
    have : Module.FaithfullyFlat S S'₁ := Module.FaithfullyFlat.trans S S' S'₁

    obtain ⟨u'₁, hu'₁⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (algebraMap S' S'₁) u'
    have hrig₁ : Nonempty ((Scheme.Modules.pullback (u'₁.L.one (𝟙 _)).1).obj u'₁.pol ≅ SheafOfModules.unit (Spec (CommRingCat.of S'₁)).ringCatSheaf) :=
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.nonempty_pullback_one_pol_iso_unit_of_pullback (algebraMap S' S'₁) u' u'₁ hu'₁ hNtriv

    have hdesc₁ : ∀ (w₁ w₂ : PolarisedAbelianScheme g d n (S'₁ ⊗[S] S'₁)),
        PolarisedAbelianScheme.IsPullback (Algebra.TensorProduct.includeLeft : S'₁ →ₐ[S] S'₁ ⊗[S] S'₁).toRingHom u'₁ w₁ →
        PolarisedAbelianScheme.IsPullback (Algebra.TensorProduct.includeRight : S'₁ →ₐ[S] S'₁ ⊗[S] S'₁).toRingHom u'₁ w₂ →
        PolarisedAbelianScheme.Iso w₁ w₂ := by
      intro w₁ w₂ hw₁ hw₂
      obtain ⟨hIsoRefl, hIsoSymm, hIsoTrans⟩ :=
        AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := d) (n := n) (S := S'₁ ⊗[S] S'₁)
      obtain ⟨hcongr, -⟩ := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (g := g) (d := d) (n := n) (S := S') (S' := S'₁ ⊗[S] S'₁)
      let ι : S' →ₐ[S] S'₁ := IsScalarTower.toAlgHom S S' S'₁
      let σ : S' ⊗[S] S' →ₐ[S] S'₁ ⊗[S] S'₁ := Algebra.TensorProduct.map ι ι
      obtain ⟨v₁, hv₁⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback
        (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u'
      obtain ⟨v₂, hv₂⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback
        (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u'
      have hI : PolarisedAbelianScheme.Iso v₁ v₂ := hdesc v₁ v₂ hv₁ hv₂
      obtain ⟨v₁', hv₁'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback σ.toRingHom v₁
      obtain ⟨v₂', hv₂'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback σ.toRingHom v₂
      have hI' : PolarisedAbelianScheme.Iso v₁' v₂' :=
        AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange σ.toRingHom v₁ v₂ v₁' v₂' hI hv₁' hv₂'

      have e₁ : (Algebra.TensorProduct.includeLeft : S'₁ →ₐ[S] S'₁ ⊗[S] S'₁).toRingHom.comp (algebraMap S' S'₁) =
          σ.toRingHom.comp (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom := by
        ext x; simp [σ, ι, Algebra.TensorProduct.includeLeft_apply]
      have e₂ : (Algebra.TensorProduct.includeRight : S'₁ →ₐ[S] S'₁ ⊗[S] S'₁).toRingHom.comp (algebraMap S' S'₁) =
          σ.toRingHom.comp (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom := by
        ext x; simp [σ, ι, Algebra.TensorProduct.includeRight_apply]
      have hw₁' := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u' u'₁ w₁ hu'₁ hw₁
      have hw₂' := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u' u'₁ w₂ hu'₁ hw₂
      have hv₁'' := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u' v₁ v₁' hv₁ hv₁'
      have hv₂'' := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u' v₂ v₂' hv₂ hv₂'
      have j₁ : PolarisedAbelianScheme.Iso w₁ v₁' :=
        AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ u' w₁ v₁' hw₁' (hcongr _ _ u' v₁' e₁.symm hv₁'')
      have j₂ : PolarisedAbelianScheme.Iso w₂ v₂' :=
        AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ u' w₂ v₂' hw₂' (hcongr _ _ u' v₂' e₂.symm hv₂'')
      exact hIsoTrans _ _ _ j₁ (hIsoTrans _ _ _ hI' (hIsoSymm _ _ j₂))

    obtain ⟨⟨u, hu⟩, -⟩ :=
      AlgebraicGeometry.PolarisedAbelianScheme.exists_descent_and_iso_of_faithfullyFlat_of_three_le_of_rigidified hn hn' S'₁ u'₁ hrig₁ hdesc₁

    refine ⟨u, fun v hv => ?_⟩
    obtain ⟨v₁, hv₁⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (algebraMap S' S'₁) v
    have hv₁' : PolarisedAbelianScheme.IsPullback (algebraMap S S'₁) u v₁ := by
      have := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S S') (algebraMap S' S'₁) u v v₁ hv hv₁
      exact (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (g := g) (d := d) (n := n)).1 _ _ u v₁
        (IsScalarTower.algebraMap_eq S S' S'₁).symm this
    have hIso₁ : PolarisedAbelianScheme.Iso v₁ u'₁ := hu v₁ hv₁'
    exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le hn hnS' S'₁ v u' v₁ u'₁ hv₁ hu'₁ hIso₁
  · intro u₁ u₂ v₁ v₂ h₁ h₂ h
    exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_of_faithfullyFlat_of_three_le hn hn' S' u₁ u₂ v₁ v₂ h₁ h₂ h
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_descent_and_iso_of_faithfullyFlat_of_three_le_type0
end FermatProofs
