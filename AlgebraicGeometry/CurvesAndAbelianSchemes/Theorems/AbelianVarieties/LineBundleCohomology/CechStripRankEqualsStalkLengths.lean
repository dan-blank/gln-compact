import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.LocalizedCechVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Modules.FinrankSumLocalLengths

namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_restrict_preimage_snd_sliceAt_fromSpec


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace StripDressing

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] {X : Scheme.{u}}
  (πk : X ⟶ Spec (CommRingCat.of k)) (πS : X ⟶ Spec (CommRingCat.of S)) (M : X.Modules) (𝒦 : X.OrderedAffineCover)
  (hkey : ∀ (U : X.Opens) (r : k),
    (πk.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) =
      (πS.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (algebraMap k S r)))

theorem d_eq (i : ℕ) (c : (OModulePresheaf.ofModules πk M).cochain 𝒦 i) :
    (OModulePresheaf.ofModules πk M).d 𝒦 i c = (OModulePresheaf.ofModules πS M).d 𝒦 i c := by
  funext s
  rw [OModulePresheaf.d_apply, OModulePresheaf.d_apply]
  rfl

include hkey in
theorem smul_eq (i : ℕ) (r : k) (c : (OModulePresheaf.ofModules πk M).cochain 𝒦 i) (s : 𝒦.Idx i) :
    (r • c) s = ((algebraMap k S r) • (show (OModulePresheaf.ofModules πS M).cochain 𝒦 i from c)) s := by
  show (Scheme.TwoAffineOpenCover.algebraOfHom πk (𝒦.inter s)).algebraMap r • c s =
    (Scheme.TwoAffineOpenCover.algebraOfHom πS (𝒦.inter s)).algebraMap (algebraMap k S r) • c s
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, hkey]

include hkey in

theorem nonempty_H0_equiv :
    letI : Module k ↥((OModulePresheaf.ofModules πS M).H0 𝒦) := Module.compHom _ (algebraMap k S)
    Nonempty (↥((OModulePresheaf.ofModules πk M).H0 𝒦) ≃ₗ[k] ↥((OModulePresheaf.ofModules πS M).H0 𝒦)) := by
  let : Module k ↥((OModulePresheaf.ofModules πS M).H0 𝒦) := Module.compHom _ (algebraMap k S)
  have hd := d_eq πk πS M 𝒦
  let ψ : ↥((OModulePresheaf.ofModules πk M).H0 𝒦) ≃ₗ[k] ↥((OModulePresheaf.ofModules πS M).H0 𝒦) :=
    { toFun := fun x => ⟨x.1, by have hx := x.2; rw [LinearMap.mem_ker] at hx ⊢; rw [← hd]; exact hx⟩
      invFun := fun y => ⟨y.1, by have hy := y.2; rw [LinearMap.mem_ker] at hy ⊢; rw [hd]; exact hy⟩
      map_add' := fun x y => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        funext s
        exact smul_eq πk πS M 𝒦 hkey 0 r x.1 s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨ψ⟩

include hkey in

theorem nonempty_HSucc_equiv (q : ℕ) :
    letI : Module k ((OModulePresheaf.ofModules πS M).HSucc 𝒦 q) := Module.compHom _ (algebraMap k S)
    Nonempty ((OModulePresheaf.ofModules πk M).HSucc 𝒦 q ≃ₗ[k] (OModulePresheaf.ofModules πS M).HSucc 𝒦 q) := by
  let instHS : Module k ((OModulePresheaf.ofModules πS M).HSucc 𝒦 q) := Module.compHom _ (algebraMap k S)
  have hd := d_eq πk πS M 𝒦
  let kerEq : ↥(LinearMap.ker ((OModulePresheaf.ofModules πk M).d 𝒦 (q + 1))) ≃+
      ↥(LinearMap.ker ((OModulePresheaf.ofModules πS M).d 𝒦 (q + 1))) :=
    { toFun := fun x => ⟨x.1, by have hx := x.2; rw [LinearMap.mem_ker] at hx ⊢; rw [← hd]; exact hx⟩
      invFun := fun y => ⟨y.1, by have hy := y.2; rw [LinearMap.mem_ker] at hy ⊢; rw [hd]; exact hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hP : ((LinearMap.range ((OModulePresheaf.ofModules πk M).d 𝒦 q)).comap
        (LinearMap.ker ((OModulePresheaf.ofModules πk M).d 𝒦 (q + 1))).subtype).toAddSubgroup.map kerEq.toAddMonoidHom =
      ((LinearMap.range ((OModulePresheaf.ofModules πS M).d 𝒦 q)).comap
        (LinearMap.ker ((OModulePresheaf.ofModules πS M).d 𝒦 (q + 1))).subtype).toAddSubgroup := by
    ext y
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c, (OModulePresheaf.ofModules πk M).d 𝒦 q c = x.1 := hx
      show ∃ c, (OModulePresheaf.ofModules πS M).d 𝒦 q c = x.1
      exact ⟨c, by rw [← hd]; exact hc⟩
    · intro hy
      obtain ⟨c, hc⟩ : ∃ c, (OModulePresheaf.ofModules πS M).d 𝒦 q c = y.1 := hy
      refine ⟨kerEq.symm y, ?_, kerEq.apply_symm_apply y⟩
      show ∃ c, (OModulePresheaf.ofModules πk M).d 𝒦 q c = y.1
      exact ⟨c, by rw [hd]; exact hc⟩
  let qEq := QuotientAddGroup.congr _ _ kerEq hP
  have hker_smul : ∀ (r : k) (x : ↥(LinearMap.ker ((OModulePresheaf.ofModules πk M).d 𝒦 (q + 1)))),
      kerEq (r • x) = (algebraMap k S r) • kerEq x := by
    intro r x
    apply Subtype.ext
    funext s
    exact smul_eq πk πS M 𝒦 hkey (q + 1) r x.1 s
  let ψ : (OModulePresheaf.ofModules πk M).HSucc 𝒦 q ≃ₗ[k] (OModulePresheaf.ofModules πS M).HSucc 𝒦 q :=
    { toFun := qEq
      invFun := qEq.symm
      map_add' := fun x y => qEq.map_add x y
      map_smul' := by
        intro r x
        induction x using Submodule.Quotient.induction_on with
        | _ y =>
          have h1 : ∀ z, qEq (Submodule.Quotient.mk z) = Submodule.Quotient.mk (kerEq z) := fun z => rfl
          rw [← Submodule.Quotient.mk_smul, h1, h1, hker_smul]
          show Submodule.Quotient.mk ((algebraMap k S r) • kerEq y) =
            (algebraMap k S r) • (Submodule.Quotient.mk (kerEq y) : (OModulePresheaf.ofModules πS M).HSucc 𝒦 q)
          rw [Submodule.Quotient.mk_smul]
      left_inv := fun x => qEq.symm_apply_apply x
      right_inv := fun x => qEq.apply_symm_apply x }
  exact ⟨ψ⟩

end StripDressing

theorem solution
    {k : Type u} [CommRing k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k)) [IsSeparated f]
    (F : (pullback f f).Modules) (hF : Scheme.Modules.IsInvertible F)
    (𝒰 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V)
    (W : (pullback f f).Opens) (hW : W = (pullback.snd f f) ⁻¹ᵁ V)
    (𝔚 : (W : Scheme.{u}).OrderedAffineCover) :
    letI S : Type u := ↥Γ(A, V)
    letI σ : Spec (CommRingCat.of S) ⟶ A := hV.fromSpec
    letI tS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of k) := σ ≫ f
    letI xS : SchemeHomOver tS f := ⟨σ, rfl⟩
    letI FS : (pullback f tS).Modules := (Scheme.Modules.pullback (sliceAt f xS)).obj F
    letI _ : IsAffineHom (pullback.fst f tS) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰S : (pullback f tS).OrderedAffineCover := 𝒰.comap (pullback.fst f tS)
    letI GS := OModulePresheaf.ofModules (pullback.snd f tS) FS
    letI GW := OModulePresheaf.ofModules (W.ι ≫ pullback.fst f f ≫ f) (F.restrict W.ι)
    letI _ : Algebra k S := Scheme.TwoAffineOpenCover.algebraOfHom f V
    letI _ : Module k ↥(GS.H0 𝒰S) := Module.compHom _ (algebraMap k S)
    letI _ : ∀ q : ℕ, Module k (GS.HSucc 𝒰S q) := fun q => Module.compHom _ (algebraMap k S)
    Nonempty (↥(GW.H0 𝔚) ≃ₗ[k] ↥(GS.H0 𝒰S)) ∧
      ∀ q : ℕ, Nonempty (GW.HSucc 𝔚 q ≃ₗ[k] GS.HSucc 𝒰S q) := by

  let S : Type u := ↥Γ(A, V)
  let σ : Spec (CommRingCat.of S) ⟶ A := hV.fromSpec
  let tS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of k) := σ ≫ f
  let xS : SchemeHomOver tS f := ⟨σ, rfl⟩
  let j : pullback f tS ⟶ pullback f f := sliceAt f xS

  let ι₀ : pullback (pullback.snd f f) σ ≅ pullback f tS := pullbackLeftPullbackSndIso f f σ
  have hj : j = ι₀.inv ≫ pullback.fst (pullback.snd f f) σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, pullback.condition, ← Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd]
      exact pullback.lift_snd _ _ _
  have hjopen : IsOpenImmersion j := by rw [hj]; infer_instance
  have hrange : Set.range j.base = Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι, hW, hj]
    show Set.range (⇑(pullback.fst (pullback.snd f f) σ).base ∘ ⇑ι₀.inv.base) = _
    have hsurj : Function.Surjective ⇑ι₀.inv := (Scheme.homeoOfIso ι₀.symm).surjective
    rw [hsurj.range_comp, Scheme.Pullback.range_fst, IsAffineOpen.range_fromSpec]
    rfl

  let Φ : pullback f tS ≅ (W : Scheme.{u}) := IsOpenImmersion.isoOfRangeEq j W.ι hrange
  have hΦ : Φ.hom ≫ W.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j W.ι hrange

  have hF' : Scheme.Modules.IsInvertible (F.restrict W.ι) := by
    obtain ⟨h⟩ := Scheme.Modules.IsInvertible.pullback W.ι hF
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hx, ⟨i⟩⟩ := h x
    exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app F) ≪≫ i⟩⟩
  let e : (Scheme.Modules.pullback (sliceAt f xS)).obj F ≅
      (Scheme.Modules.pullback Φ.hom).obj (F.restrict W.ι) :=
    ((Scheme.Modules.pullbackCongr hΦ).app F).symm ≪≫ ((Scheme.Modules.pullbackComp Φ.hom W.ι).app F).symm ≪≫
      (Scheme.Modules.pullback Φ.hom).mapIso ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app F).symm

  have : IsAffineHom (pullback.fst f tS) := MorphismProperty.pullback_fst _ _ inferInstance
  let 𝒰S : (pullback f tS).OrderedAffineCover := 𝒰.comap (pullback.fst f tS)
  have hT := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso_pullback_of_isIso (R := k)
    (W.ι ≫ pullback.fst f f ≫ f) Φ.hom (F.restrict W.ι) hF' ((Scheme.Modules.pullback (sliceAt f xS)).obj F) e 𝒰S 𝔚
  have e0 := hT.1.some
  have eS := hT.2

  let FS : (pullback f tS).Modules := (Scheme.Modules.pullback (sliceAt f xS)).obj F
  let ρ : pullback f tS ⟶ Spec (CommRingCat.of k) := Φ.hom ≫ W.ι ≫ pullback.fst f f ≫ f
  have hρ : ρ = pullback.snd f tS ≫ σ ≫ f := by
    show Φ.hom ≫ W.ι ≫ pullback.fst f f ≫ f = _
    rw [← Category.assoc Φ.hom, hΦ]
    show sliceAt f xS ≫ pullback.fst f f ≫ f = _
    rw [← Category.assoc, show sliceAt f xS ≫ pullback.fst f f = pullback.fst f tS from pullback.lift_fst _ _ _,
      pullback.condition]

  have hσapp : σ.appLE V ⊤ (by rw [IsAffineOpen.fromSpec_preimage_self]) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc]
    have hmaps : ∀ (a : Opposite.op ⊤ ⟶ Opposite.op (σ ⁻¹ᵁ V)) (b : Opposite.op (σ ⁻¹ᵁ V) ⟶ Opposite.op ⊤),
        (Spec (CommRingCat.of S)).presheaf.map a ≫ (Spec (CommRingCat.of S)).presheaf.map b = 𝟙 _ := by
      intro a b
      rw [← CategoryTheory.Functor.map_comp, show a ≫ b = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    change (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ (Spec (CommRingCat.of S)).presheaf.map _ ≫
      (Spec (CommRingCat.of S)).presheaf.map _ = _
    rw [hmaps, Category.comp_id]
  have key : ∀ (U : (pullback f tS).Opens) (r : k),
      (ρ.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) =
        ((pullback.snd f tS).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
          ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r))) := by
    suffices H : ∀ (ρ' : pullback f tS ⟶ Spec (CommRingCat.of k)), ρ' = pullback.snd f tS ≫ σ ≫ f →
        ∀ (U : (pullback f tS).Opens) (r : k),
          (ρ'.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) =
            ((pullback.snd f tS).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
              ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r))) from H ρ hρ
    intro ρ' h U r
    subst h
    have h1 : (pullback.snd f tS ≫ σ ≫ f).appLE ⊤ U le_top =
        (σ ≫ f).appLE ⊤ ⊤ le_top ≫ (pullback.snd f tS).appLE ⊤ U le_top :=
      (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
    have h2 : (σ ≫ f).appLE ⊤ ⊤ le_top =
        f.appLE ⊤ V le_top ≫ σ.appLE V ⊤ (by rw [IsAffineOpen.fromSpec_preimage_self]) :=
      (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
    rw [h1, h2, hσapp]
    rfl

  let instAlg : Algebra k S := Scheme.TwoAffineOpenCover.algebraOfHom f V
  have key' : ∀ (U : (pullback f tS).Opens) (r : k),
      (ρ.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) =
        ((pullback.snd f tS).appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (algebraMap k S r)) :=
    fun U r => by rw [key U r]; rfl
  have ψ0 := (StripDressing.nonempty_H0_equiv ρ (pullback.snd f tS) FS 𝒰S key').some
  refine ⟨⟨e0.symm.trans ψ0⟩, fun q => ?_⟩
  have eq := (eS q).some
  have ψS := (StripDressing.nonempty_HSucc_equiv ρ (pullback.snd f tS) FS 𝒰S key' q).some
  exact ⟨eq.symm.trans ψS⟩
end S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_restrict_preimage_snd_sliceAt_fromSpec
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_restrict_preimage_snd_sliceAt_fromSpec
    {k : Type u} [CommRing k] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of k)) [IsSeparated f]
    (F : (pullback f f).Modules) (hF : Scheme.Modules.IsInvertible F)
    (𝒰 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V)
    (W : (pullback f f).Opens) (hW : W = (pullback.snd f f) ⁻¹ᵁ V)
    (𝔚 : (W : Scheme.{u}).OrderedAffineCover) :
    letI S : Type u := ↥Γ(A, V)
    letI σ : Spec (CommRingCat.of S) ⟶ A := hV.fromSpec
    letI tS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of k) := σ ≫ f
    letI xS : SchemeHomOver tS f := ⟨σ, rfl⟩
    letI FS : (pullback f tS).Modules := (Scheme.Modules.pullback (sliceAt f xS)).obj F
    letI _ : IsAffineHom (pullback.fst f tS) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰S : (pullback f tS).OrderedAffineCover := 𝒰.comap (pullback.fst f tS)
    letI GS := OModulePresheaf.ofModules (pullback.snd f tS) FS
    letI GW := OModulePresheaf.ofModules (W.ι ≫ pullback.fst f f ≫ f) (F.restrict W.ι)
    letI _ : Algebra k S := Scheme.TwoAffineOpenCover.algebraOfHom f V
    letI _ : Module k ↥(GS.H0 𝒰S) := Module.compHom _ (algebraMap k S)
    letI _ : ∀ q : ℕ, Module k (GS.HSucc 𝒰S q) := fun q => Module.compHom _ (algebraMap k S)
    Nonempty (↥(GW.H0 𝔚) ≃ₗ[k] ↥(GS.H0 𝒰S)) ∧
      ∀ q : ℕ, Nonempty (GW.HSucc 𝔚 q ≃ₗ[k] GS.HSucc 𝒰S q) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_cechEquiv_restrict_preimage_snd_sliceAt_fromSpec.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_finite_and_finrank_cech_restrict_strip_eq_sum_toNat_length_cech_sliceAt_stalk


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation TensorProduct"

universe u v w

namespace LocLength

theorem length_eq_of_bijective {R : Type u} {R' : Type v} [Ring R] [Ring R'] (σ : R →+* R') [RingHomSurjective σ]
    {M : Type w} {M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    (f : M →ₛₗ[σ] M') (hf : Function.Bijective f) : Module.length R M = Module.length R' M' := by
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

end LocLength

namespace StripReduce

theorem locLength
    {S : Type} [CommRing S] (𝔭 : Ideal S) [𝔭.IsPrime]
    (B : Type) [CommRing B] [Algebra S B] [IsLocalization.AtPrime B 𝔭]
    (H : Type) [AddCommGroup H] [Module S H] :
    Module.length (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl H) = Module.length B (B ⊗[S] H) := by
  classical
  let σ : Localization.AtPrime 𝔭 ≃ₐ[S] B := Localization.algEquiv 𝔭.primeCompl B
  have : RingHomSurjective (σ : Localization.AtPrime 𝔭 →+* B) := ⟨σ.surjective⟩

  let τ : Localization.AtPrime 𝔭 ⊗[S] H ≃ₗ[S] B ⊗[S] H := TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl S H)
  have hτ : ∀ (l : Localization.AtPrime 𝔭) (x : Localization.AtPrime 𝔭 ⊗[S] H), τ (l • x) = σ l • τ x := by
    intro l x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      simp only [τ, TensorProduct.smul_tmul', TensorProduct.congr_tmul, LinearEquiv.refl_apply, smul_eq_mul]
      rw [show σ.toLinearEquiv (l * a) = σ l * σ a from map_mul σ l a]
      rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

  let e₁ := LocalizedModule.equivTensorProduct 𝔭.primeCompl H
  let f : LocalizedModule 𝔭.primeCompl H →ₛₗ[(σ : Localization.AtPrime 𝔭 →+* B)] B ⊗[S] H :=
    { toFun := fun m => τ (e₁ m)
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun l m => by
        simp only [LinearEquiv.map_smul, RingHom.coe_coe]
        exact hτ l (e₁ m) }
  have hf : Function.Bijective f := (τ.bijective).comp e₁.bijective
  exact LocLength.length_eq_of_bijective (σ : Localization.AtPrime 𝔭 →+* B) f hf

theorem isClosed_singleton_base
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f)) (y' : KM) :
    IsClosed ({κ.base y'} : Set A) := by
  have := hκ
  have := hfin

  obtain ⟨hAff, hmod⟩ := (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).1 (inferInstance : IsFinite (κ ≫ f))
  let : Algebra Γ(Spec (CommRingCat.of K), ⊤) Γ(KM, ⊤) := (κ ≫ f).appTop.hom.toAlgebra
  have : Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(KM, ⊤) := hmod
  have hF : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField K)
  let : Field Γ(Spec (CommRingCat.of K), ⊤) := hF.toField
  have : IsArtinianRing Γ(KM, ⊤) := IsArtinianRing.of_finite Γ(Spec (CommRingCat.of K), ⊤) _
  have : IsAffine KM := hAff

  have hy' : IsClosed ({y'} : Set KM) := by
    let h := Scheme.homeoOfIso KM.isoSpec
    have : ({y'} : Set KM) = h ⁻¹' {h y'} := by
      ext z; simp [h.injective.eq_iff]
    rw [this]
    exact (isClosed_singleton (x := h y')).preimage h.continuous
  have := (Scheme.Hom.isClosedEmbedding κ).isClosedMap _ hy'
  rwa [Set.image_singleton] at this

theorem isMaximal_primeIdealOf_base
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (V : A.Opens) (hV : IsAffineOpen V) (y' : KM) (hy : κ.base y' ∈ V) :
    ((hV.primeIdealOf ⟨κ.base y', hy⟩).asIdeal).IsMaximal :=
  hV.primeIdealOf_isMaximal_of_isClosed ⟨κ.base y', hy⟩ (isClosed_singleton_base K f κ hκ hfin y')

theorem primeIdealOf_base_injective
    {A : Scheme.{0}} {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ)
    (V : A.Opens) (hV : IsAffineOpen V) (y₁ y₂ : KM) (h₁ : κ.base y₁ ∈ V) (h₂ : κ.base y₂ ∈ V)
    (h : hV.primeIdealOf ⟨κ.base y₁, h₁⟩ = hV.primeIdealOf ⟨κ.base y₂, h₂⟩) : y₁ = y₂ := by
  have := hκ
  apply (Scheme.Hom.isClosedEmbedding κ).injective
  have e₁ := hV.fromSpec_primeIdealOf ⟨κ.base y₁, h₁⟩
  have e₂ := hV.fromSpec_primeIdealOf ⟨κ.base y₂, h₂⟩
  rw [h] at e₁
  exact e₁.symm.trans e₂

theorem exists_eq_primeIdealOf_base
    {A : Scheme.{0}} {KM : Scheme.{0}} (κ : KM ⟶ A)
    (V : A.Opens) (hV : IsAffineOpen V) (𝔪 : MaximalSpectrum ↥Γ(A, V))
    (h𝔪 : hV.fromSpec.base 𝔪.toPrimeSpectrum ∈ Set.range κ.base) :
    ∃ (y' : KM) (hy : κ.base y' ∈ V), 𝔪.toPrimeSpectrum = hV.primeIdealOf ⟨κ.base y', hy⟩ := by
  obtain ⟨y', hy'⟩ := h𝔪
  have hV' : hV.fromSpec.base 𝔪.toPrimeSpectrum ∈ (V : Set A) := by
    rw [← hV.range_fromSpec]; exact ⟨_, rfl⟩
  refine ⟨y', hy' ▸ hV', ?_⟩
  apply (Scheme.Hom.isOpenEmbedding hV.fromSpec).injective
  rw [hV.fromSpec_primeIdealOf]
  exact hy'.symm

theorem finiteType_sections
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (V : A.Opens) (hV : IsAffineOpen V) :
    letI : Algebra K ↥Γ(A, V) := Scheme.TwoAffineOpenCover.algebraOfHom f V
    Algebra.FiniteType K ↥Γ(A, V) := by
  have h1 : (f.appLE ⊤ V le_top).hom.FiniteType :=
    f.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of K))) hV le_top
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective
  exact h1.comp h2

theorem finite_cech_slice_chart
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [IsProper f] [LocallyOfFiniteType f]
    (F : (pullback f f).Modules) (hF : Scheme.Modules.IsInvertible F)
    (𝒦 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V) :
    letI S : Type := ↥Γ(A, V)
    letI σ : Spec (CommRingCat.of S) ⟶ A := hV.fromSpec
    letI tS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of K) := σ ≫ f
    letI xS : SchemeHomOver tS f := ⟨σ, rfl⟩
    letI FS : (pullback f tS).Modules := (Scheme.Modules.pullback (sliceAt f xS)).obj F
    letI _ : IsAffineHom (pullback.fst f tS) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰S : (pullback f tS).OrderedAffineCover := 𝒦.comap (pullback.fst f tS)
    letI GS := OModulePresheaf.ofModules (pullback.snd f tS) FS
    Module.Finite S ↥(GS.H0 𝒰S) ∧ ∀ i : ℕ, Module.Finite S (GS.HSucc 𝒰S i) := by
  let : Algebra K ↥Γ(A, V) := Scheme.TwoAffineOpenCover.algebraOfHom f V
  have : Algebra.FiniteType K ↥Γ(A, V) := finiteType_sections K f V hV
  have : IsNoetherianRing ↥Γ(A, V) := Algebra.FiniteType.isNoetherianRing K _
  exact (OModulePresheaf.cechFinite_iff _ _).1
    (OModulePresheaf.cechFinite_ofModules_of_locallyTrivial (pullback.snd f (hV.fromSpec ≫ f)) _
      (hF.pullback _).exists_trivialization _)

theorem perPoint
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [IsSeparated f]
    (F : (pullback f f).Modules) (hF : Scheme.Modules.IsInvertible F)
    (𝒦 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V) (y : A) (hy : y ∈ V) :

    letI S : Type := ↥Γ(A, V)
    letI σ : Spec (CommRingCat.of S) ⟶ A := hV.fromSpec
    letI tS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of K) := σ ≫ f
    letI xS : SchemeHomOver tS f := ⟨σ, rfl⟩
    letI FS : (pullback f tS).Modules := (Scheme.Modules.pullback (sliceAt f xS)).obj F
    letI _ : IsAffineHom (pullback.fst f tS) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰S : (pullback f tS).OrderedAffineCover := 𝒦.comap (pullback.fst f tS)
    letI GS := OModulePresheaf.ofModules (pullback.snd f tS) FS
    letI 𝔪 : Ideal S := (hV.primeIdealOf ⟨y, hy⟩).asIdeal

    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules := (Scheme.Modules.pullback (sliceAt f xR)).obj F
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI Gy := OModulePresheaf.ofModules (pullback.snd f tR) FR
    Module.length (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl ↥(GS.H0 𝒰S)) = Module.length R ↥(Gy.H0 𝒦R) ∧
      ∀ q : ℕ, Module.length (Localization.AtPrime 𝔪) (LocalizedModule 𝔪.primeCompl (GS.HSucc 𝒰S q)) =
        Module.length R (Gy.HSucc 𝒦R q) := by
  classical

  let alg : Algebra ↥Γ(A, V) ↥(A.presheaf.stalk y) := A.presheaf.algebra_section_stalk ⟨y, hy⟩
  have hloc : IsLocalization.AtPrime (↥(A.presheaf.stalk y)) (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hy⟩
  have hflat : Module.Flat ↥Γ(A, V) ↥(A.presheaf.stalk y) :=
    IsLocalization.flat _ (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl

  have hx : A.fromSpecStalk y =
      Scheme.TwoAffineOpenCover.specMap ↥Γ(A, V) ↥(A.presheaf.stalk y) ≫ hV.fromSpec := by
    rw [← hV.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk]
    change Spec.map (A.presheaf.germ V y hy) ≫ hV.fromSpec =
      Spec.map (CommRingCat.ofHom (A.presheaf.germ V y hy).hom) ≫ hV.fromSpec
    rw [CommRingCat.ofHom_hom]

  have hS := @AlgebraicGeometry.Polarisation.nonempty_cechEquiv_sliceAt_comap_baseChange_of_isAffineOpen
    K _ A f _ F hF 𝒦 V hV ↥(A.presheaf.stalk y) _ alg (A.fromSpecStalk y ≫ f) ⟨A.fromSpecStalk y, rfl⟩ hx

  have : IsSeparated (pullback.snd f (hV.fromSpec ≫ f)) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f)) := MorphismProperty.pullback_fst _ _ inferInstance
  have htriv := (hF.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).exists_trivialization
  have hB := (AlgebraicGeometry.OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial
    (pullback.snd f (hV.fromSpec ≫ f)) (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f)))
    ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).obj F)
    htriv ↥(A.presheaf.stalk y)).2 hflat
  refine ⟨?_, fun q => ?_⟩
  · exact (locLength (hV.primeIdealOf ⟨y, hy⟩).asIdeal ↥(A.presheaf.stalk y) _).trans
      ((hS.1.some.trans hB.1.some).length_eq).symm
  · exact (locLength (hV.primeIdealOf ⟨y, hy⟩).asIdeal ↥(A.presheaf.stalk y) _).trans
      (((hS.2 q).some.trans (hB.2 q).some).length_eq).symm

theorem isInvertible_F
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N) :
    Scheme.Modules.IsInvertible (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) := by
  have hd : Scheme.Modules.IsInvertible (Scheme.Modules.dual M) := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1
  refine Scheme.Modules.IsInvertible.tensor_monoidalV2 ?_ (Scheme.Modules.IsInvertible.pullback _ hN)
  unfold mumfordBundle
  exact Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ hM)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ hd)
      (Scheme.Modules.IsInvertible.pullback _ hd))

theorem chartCount
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (V : A.Opens) (hV : IsAffineOpen V) (TV : Finset KM) (hTV : ∀ y' : KM, y' ∈ TV ↔ κ.base y' ∈ V)
    (H : Type) [AddCommGroup H] [Module ↥Γ(A, V) H] [Module.Finite ↥Γ(A, V) H]
    (off : ∀ 𝔪 : MaximalSpectrum ↥Γ(A, V), hV.fromSpec.base 𝔪.toPrimeSpectrum ∉ Set.range κ.base →
      Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl H))
    (ℓ : KM → ℕ∞)
    (per : ∀ (y' : KM) (hy : κ.base y' ∈ V),
      Module.length (Localization.AtPrime (hV.primeIdealOf ⟨κ.base y', hy⟩).asIdeal)
        (LocalizedModule (hV.primeIdealOf ⟨κ.base y', hy⟩).asIdeal.primeCompl H) = ℓ y') :
    letI : Algebra K ↥Γ(A, V) := Scheme.TwoAffineOpenCover.algebraOfHom f V
    letI : Module K H := Module.compHom H (algebraMap K ↥Γ(A, V))
    Module.Finite K H ∧ Module.finrank K H = ∑ y' ∈ TV, (ℓ y').toNat := by
  classical
  let alg : Algebra K ↥Γ(A, V) := Scheme.TwoAffineOpenCover.algebraOfHom f V
  let modK : Module K H := Module.compHom H (algebraMap K ↥Γ(A, V))
  have : IsScalarTower K ↥Γ(A, V) H :=
    ⟨fun k s h => by
      change (algebraMap K ↥Γ(A, V) k * s) • h = algebraMap K ↥Γ(A, V) k • (s • h)
      rw [mul_smul]⟩
  have : Algebra.FiniteType K ↥Γ(A, V) := finiteType_sections K f V hV

  let mx : ↥TV → MaximalSpectrum ↥Γ(A, V) := fun y' =>
    ⟨(hV.primeIdealOf ⟨κ.base y'.1, (hTV y'.1).mp y'.2⟩).asIdeal,
      isMaximal_primeIdealOf_base K f κ hκ hfin V hV y'.1 ((hTV y'.1).mp y'.2)⟩
  have hmx_inj : Function.Injective mx := by
    intro a b hab
    apply Subtype.ext
    apply primeIdealOf_base_injective κ hκ V hV a.1 b.1 ((hTV a.1).mp a.2) ((hTV b.1).mp b.2)
    apply PrimeSpectrum.ext
    exact congrArg MaximalSpectrum.asIdeal hab
  let T' : Finset (MaximalSpectrum ↥Γ(A, V)) := TV.attach.image mx
  have hT' : ∀ 𝔪 : MaximalSpectrum ↥Γ(A, V), 𝔪 ∉ T' → Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl H) := by
    intro 𝔪 h𝔪
    apply off 𝔪
    intro hmem
    apply h𝔪
    obtain ⟨y', hy, heq⟩ := exists_eq_primeIdealOf_base κ V hV 𝔪 hmem
    refine Finset.mem_image.mpr ⟨⟨y', (hTV y').mpr hy⟩, Finset.mem_attach _ _, ?_⟩
    apply MaximalSpectrum.ext
    change (hV.primeIdealOf ⟨κ.base y', hy⟩).asIdeal = 𝔪.asIdeal
    rw [← heq]
    rfl
  have hFS := Module.finite_and_finrank_eq_sum_length_localizedModule_of_forall_subsingleton K ↥Γ(A, V) H T' hT'
  refine ⟨hFS.1, ?_⟩
  have hsum := hFS.2.2
  rw [Finset.sum_image (fun a _ b _ h => hmx_inj h)] at hsum
  have hsum' : (Module.finrank K H : ℕ∞) = ∑ y' ∈ TV, ℓ y' := by
    rw [hsum, ← Finset.sum_attach TV (fun y' => ℓ y')]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact per x.1 ((hTV x.1).mp x.2)

  have hne : ∀ y' ∈ TV, ℓ y' ≠ ⊤ := by
    intro y' hy'
    refine ne_top_of_le_ne_top ?_ (Finset.single_le_sum (f := fun y' => ℓ y') (fun i _ => zero_le) hy')
    rw [← hsum']
    exact ENat.natCast_ne_top _
  have : (∑ y' ∈ TV, ℓ y') = ((∑ y' ∈ TV, (ℓ y').toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun y' hy' => (ENat.natCast_toNat (hne y' hy')).symm)
  rw [this] at hsum'
  exact_mod_cast hsum'

end StripReduce

open StripReduce in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover)
    (V : A.Opens) (hV : IsAffineOpen V)
    (W : (pullback f f).Opens) (hW : W = (pullback.snd f f) ⁻¹ᵁ V)
    (𝔚 : (W : Scheme.{0}).OrderedAffineCover)
    (TV : Finset KM) (hTV : ∀ y' : KM, y' ∈ TV ↔ κ.base y' ∈ V) :
    letI F : (pullback f f).Modules := mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N
    letI GW := OModulePresheaf.ofModules (W.ι ≫ pullback.fst f f ≫ f) (F.restrict W.ι)
    (Module.Finite K (GW.H0 𝔚) ∧
      Module.finrank K (GW.H0 𝔚) =
        ∑ y' ∈ TV,
          letI y : A := κ.base y'
          letI R : Type := ↥(A.presheaf.stalk y)
          letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
          letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
          letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
          letI FR : (pullback f tR).Modules :=
            (Scheme.Modules.pullback (sliceAt f xR)).obj
              (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
          letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
          letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
          letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
          (Module.length R (G.H0 𝒦R)).toNat) ∧
    ∀ i : ℕ, Module.Finite K (GW.HSucc 𝔚 i) ∧
      Module.finrank K (GW.HSucc 𝔚 i) =
        ∑ y' ∈ TV,
          letI y : A := κ.base y'
          letI R : Type := ↥(A.presheaf.stalk y)
          letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
          letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
          letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
          letI FR : (pullback f tR).Modules :=
            (Scheme.Modules.pullback (sliceAt f xR)).obj
              (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
          letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
          letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
          letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
          (Module.length R (G.HSucc 𝒦R i)).toNat := by
  classical
  have : IsProper f := hA.proper
  have hF := isInvertible_F K f L M hM N hN

  have hD := @AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_restrict_preimage_snd_sliceAt_fromSpec K _ A f _
    (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV W hW 𝔚
  have hOff := AlgebraicGeometry.Polarisation.subsingleton_localizedModule_cech_comap_of_not_mem_range_of_isAffineOpen
    K f L hc hA M hM κ hκ hfin hK N hN 𝒦 V hV
  have hFinS := finite_cech_slice_chart K f (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV
  have hPP := fun (y' : KM) (hy : κ.base y' ∈ V) =>
    perPoint K f (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV (κ.base y') hy
  let algKS : Algebra K ↥Γ(A, V) := Scheme.TwoAffineOpenCover.algebraOfHom f V
  have hAffineFrobeniusStablePlaces : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f)) := MorphismProperty.pullback_fst _ _ inferInstance

  have := hFinS.1
  have c0 := chartCount K f κ hκ hfin V hV TV hTV _ (fun 𝔪 h => (hOff 𝔪 h).1)
    (fun y' : KM =>
      letI y : A := κ.base y'
      letI R : Type := ↥(A.presheaf.stalk y)
      letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
      letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
      letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
      letI FR : (pullback f tR).Modules :=
        (Scheme.Modules.pullback (sliceAt f xR)).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
      letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
      letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
      letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
      Module.length R ↥(G.H0 𝒦R)) (fun y' hy => (hPP y' hy).1)
  refine ⟨?_, fun i => ?_⟩
  · have e0 := hD.1.some
    let : Module K ↥((OModulePresheaf.ofModules (pullback.snd f (hV.fromSpec ≫ f))
        ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).H0
        (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f)))) := Module.compHom _ (algebraMap K ↥Γ(A, V))
    have := c0.1
    exact ⟨Module.Finite.equiv e0.symm, e0.finrank_eq.trans c0.2⟩
  · have := hFinS.2 i
    have ci := chartCount K f κ hκ hfin V hV TV hTV _ (fun 𝔪 h => (hOff 𝔪 h).2 i)
      (fun y' : KM =>
      letI y : A := κ.base y'
      letI R : Type := ↥(A.presheaf.stalk y)
      letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
      letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
      letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
      letI FR : (pullback f tR).Modules :=
        (Scheme.Modules.pullback (sliceAt f xR)).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
      letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
      letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
      letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
      Module.length R (G.HSucc 𝒦R i)) (fun y' hy => (hPP y' hy).2 i)
    have ei := (hD.2 i).some
    let : Module K ((OModulePresheaf.ofModules (pullback.snd f (hV.fromSpec ≫ f))
        ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).HSucc
        (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f))) i) := Module.compHom _ (algebraMap K ↥Γ(A, V))
    have := ci.1
    exact ⟨Module.Finite.equiv ei.symm, ei.finrank_eq.trans ci.2⟩
end S_AlgebraicGeometry_Polarisation_finite_and_finrank_cech_restrict_strip_eq_sum_toNat_length_cech_sliceAt_stalk
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.finite_and_finrank_cech_restrict_strip_eq_sum_toNat_length_cech_sliceAt_stalk
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover)
    (V : A.Opens) (hV : IsAffineOpen V)
    (W : (pullback f f).Opens) (hW : W = (pullback.snd f f) ⁻¹ᵁ V)
    (𝔚 : (W : Scheme.{0}).OrderedAffineCover)
    (TV : Finset KM) (hTV : ∀ y' : KM, y' ∈ TV ↔ κ.base y' ∈ V) :
    letI F : (pullback f f).Modules := mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N
    letI GW := OModulePresheaf.ofModules (W.ι ≫ pullback.fst f f ≫ f) (F.restrict W.ι)
    (Module.Finite K (GW.H0 𝔚) ∧
      Module.finrank K (GW.H0 𝔚) =
        ∑ y' ∈ TV,
          letI y : A := κ.base y'
          letI R : Type := ↥(A.presheaf.stalk y)
          letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
          letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
          letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
          letI FR : (pullback f tR).Modules :=
            (Scheme.Modules.pullback (sliceAt f xR)).obj
              (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
          letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
          letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
          letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
          (Module.length R (G.H0 𝒦R)).toNat) ∧
    ∀ i : ℕ, Module.Finite K (GW.HSucc 𝔚 i) ∧
      Module.finrank K (GW.HSucc 𝔚 i) =
        ∑ y' ∈ TV,
          letI y : A := κ.base y'
          letI R : Type := ↥(A.presheaf.stalk y)
          letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
          letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
          letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
          letI FR : (pullback f tR).Modules :=
            (Scheme.Modules.pullback (sliceAt f xR)).obj
              (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
          letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
          letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
          letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
          (Module.length R (G.HSucc 𝒦R i)).toNat := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finite_and_finrank_cech_restrict_strip_eq_sum_toNat_length_cech_sliceAt_stalk.solution
end
