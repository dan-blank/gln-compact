import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IsomorphismLocusClosed
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace StabilizerClosedSubscheme

p2m_open "AlgebraicGeometry.Scheme.Modules"

variable {X X' T : Scheme.{u}}

theorem locallyIsoOver_congr (q : X ⟶ T) {M M₁ M' M₁' : X.Modules} (e : M ≅ M₁) (e' : M' ≅ M₁') :
    LocallyIsoOver q M M' ↔ LocallyIsoOver q M₁ M₁' :=
  ⟨fun h => ((LocallyIsoOver.of_iso q e).symm.trans h).trans (LocallyIsoOver.of_iso q e'),
    fun h => ((LocallyIsoOver.of_iso q e).trans h).trans (LocallyIsoOver.of_iso q e').symm⟩

theorem locallyIsoOver_pullback_iso (q : X ⟶ T) (e : X' ≅ X) (M M' : X.Modules)
    (h : LocallyIsoOver q M M') :
    LocallyIsoOver (e.hom ≫ q) ((Scheme.Modules.pullback e.hom).obj M) ((Scheme.Modules.pullback e.hom).obj M') := by
  intro τ
  obtain ⟨U, hτ, ⟨φ⟩⟩ := h τ
  refine ⟨U, hτ, ⟨?_⟩⟩

  have hle : (e.hom ≫ q) ⁻¹ᵁ U = e.hom ⁻¹ᵁ (q ⁻¹ᵁ U) := rfl
  let r : ((e.hom ≫ q) ⁻¹ᵁ U).toScheme ⟶ (q ⁻¹ᵁ U).toScheme := e.hom ∣_ (q ⁻¹ᵁ U)
  have hr : r ≫ (q ⁻¹ᵁ U).ι = ((e.hom ≫ q) ⁻¹ᵁ U).ι ≫ e.hom := morphismRestrict_ι _ _

  let c1 : (Scheme.Modules.pullback ((e.hom ≫ q) ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback e.hom).obj M) ≅
      (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M) :=
    (Scheme.Modules.pullbackComp ((e.hom ≫ q) ⁻¹ᵁ U).ι e.hom).app M ≪≫
      (Scheme.Modules.pullbackCongr hr.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp r (q ⁻¹ᵁ U).ι).app M).symm
  let c2 : (Scheme.Modules.pullback ((e.hom ≫ q) ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback e.hom).obj M') ≅
      (Scheme.Modules.pullback r).obj ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M') :=
    (Scheme.Modules.pullbackComp ((e.hom ≫ q) ⁻¹ᵁ U).ι e.hom).app M' ≪≫
      (Scheme.Modules.pullbackCongr hr.symm).app M' ≪≫
      ((Scheme.Modules.pullbackComp r (q ⁻¹ᵁ U).ι).app M').symm
  exact c1 ≪≫ (Scheme.Modules.pullback r).mapIso φ ≪≫ c2.symm

noncomputable def pullbackInvHomIso (e : X' ≅ X) (N : X.Modules) :
    (Scheme.Modules.pullback e.inv).obj ((Scheme.Modules.pullback e.hom).obj N) ≅ N :=
  (Scheme.Modules.pullbackComp e.inv e.hom).app N ≪≫
    (Scheme.Modules.pullbackCongr e.inv_hom_id).app N ≪≫ (Scheme.Modules.pullbackId X).app N

theorem locallyIsoOver_iff_of_iso (q : X ⟶ T) (e : X' ≅ X) (M M' : X.Modules) :
    LocallyIsoOver (e.hom ≫ q) ((Scheme.Modules.pullback e.hom).obj M) ((Scheme.Modules.pullback e.hom).obj M') ↔
      LocallyIsoOver q M M' := by
  refine ⟨fun h => ?_, locallyIsoOver_pullback_iso q e M M'⟩
  have h' := locallyIsoOver_pullback_iso (e.hom ≫ q) e.symm _ _ h
  simp only [Iso.symm_hom, Iso.inv_hom_id_assoc] at h'
  exact (locallyIsoOver_congr q (pullbackInvHomIso e M) (pullbackInvHomIso e M')).mp h'

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def idPoint (f : A ⟶ Spec (CommRingCat.of R)) : SchemeHomOver f f := ⟨𝟙 A, Category.id_comp f⟩

theorem isPullback_slice {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    IsPullback (pullback.fst (pullback.snd f f) x.1 ≫ pullback.fst f f) (pullback.snd (pullback.snd f f) x.1) f t := by
  have sq := (IsPullback.of_hasPullback (pullback.snd f f) x.1).paste_horiz (IsPullback.of_hasPullback f f)
  rwa [x.2] at sq

noncomputable def sliceIso {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    Limits.pullback (pullback.snd f f) x.1 ≅ Limits.pullback f t :=
  (isPullback_slice t x).isoPullback

@[reassoc (attr := simp)]
theorem sliceIso_hom_fst {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    (sliceIso t x).hom ≫ pullback.fst f t = pullback.fst (pullback.snd f f) x.1 ≫ pullback.fst f f :=
  (isPullback_slice t x).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem sliceIso_hom_snd {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    (sliceIso t x).hom ≫ pullback.snd f t = pullback.snd (pullback.snd f f) x.1 :=
  (isPullback_slice t x).isoPullback_hom_snd

theorem mul_val_congr (L : RelativeGroupLaw R f) {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)}
    (h : t₁ = t₂) (x₁ y₁ : SchemeHomOver t₁ f) (x₂ y₂ : SchemeHomOver t₂ f) (hx : x₁.1 = x₂.1)
    (hy : y₁.1 = y₂.1) : (L.mul t₁ x₁ y₁).1 = (L.mul t₂ x₂ y₂).1 := by
  subst h
  obtain rfl : x₁ = x₂ := Subtype.ext hx
  obtain rfl : y₁ = y₂ := Subtype.ext hy
  rfl

theorem sliceIso_hom_mulRight (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver t f) :
    (sliceIso t x).hom ≫ L.mulRight t x = pullback.fst (pullback.snd f f) x.1 ≫ L.mulRight f (idPoint f) := by

  have hbase : (sliceIso t x).hom ≫ pullback.snd f t ≫ t =
      pullback.fst (pullback.snd f f) x.1 ≫ pullback.snd f f ≫ f := by
    rw [sliceIso_hom_snd_assoc, pullback.condition_assoc, x.2]
  have h1 := L.mul_natural (pullback.snd f t ≫ t) ((sliceIso t x).hom ≫ pullback.snd f t ≫ t) (sliceIso t x).hom rfl
    (L.fstPoint t) (L.sndPoint t x)
  have h2 := L.mul_natural (pullback.snd f f ≫ f) (pullback.fst (pullback.snd f f) x.1 ≫ pullback.snd f f ≫ f)
    (pullback.fst (pullback.snd f f) x.1) rfl (L.fstPoint f) (L.sndPoint f (idPoint f))
  have e1 : (sliceIso t x).hom ≫ L.mulRight t x =
      (L.mul ((sliceIso t x).hom ≫ pullback.snd f t ≫ t)
        (schemeHomOverComp (sliceIso t x).hom rfl (L.fstPoint t))
        (schemeHomOverComp (sliceIso t x).hom rfl (L.sndPoint t x))).1 := by
    rw [← h1]; rfl
  have e2 : pullback.fst (pullback.snd f f) x.1 ≫ L.mulRight f (idPoint f) =
      (L.mul (pullback.fst (pullback.snd f f) x.1 ≫ pullback.snd f f ≫ f)
        (schemeHomOverComp (pullback.fst (pullback.snd f f) x.1) rfl (L.fstPoint f))
        (schemeHomOverComp (pullback.fst (pullback.snd f f) x.1) rfl (L.sndPoint f (idPoint f)))).1 := by
    rw [← h2]; rfl
  rw [e1, e2]

  refine mul_val_congr L hbase _ _ _ _ ?_ ?_
  · simp only [schemeHomOverComp_coe, RelativeGroupLaw.fstPoint_coe, sliceIso_hom_fst]
  · simp only [schemeHomOverComp_coe, RelativeGroupLaw.sndPoint_coe, sliceIso_hom_snd_assoc, idPoint,
      Category.comp_id]
    exact (pullback.condition (f := pullback.snd f f) (g := x.1)).symm

noncomputable def pullbackCompObjIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (N : Z.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N) ≅ (Scheme.Modules.pullback (g ≫ h)).obj N :=
  (Scheme.Modules.pullbackComp g h).app N

theorem main [IsNoetherianRing R] [IsProper f] [Flat f] [GeometricallyIntegral f] (L : RelativeGroupLaw R f)
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (KL : Scheme.{u}) (ι : KL ⟶ A), IsClosedImmersion ι ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
        (∃ k : T ⟶ KL, k ≫ ι = x.1) ↔ L.IsInStabilizer 𝓛 t x := by
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨Z, ι, hι, hZ⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper
      f hH0 f ((Scheme.Modules.pullback (L.mulRight f (idPoint f))).obj 𝓛)
      ((Scheme.Modules.pullback (pullback.fst f f)).obj 𝓛) (h𝓛.pullback _) (h𝓛.pullback _)
  refine ⟨Z, ι, hι, fun t x => ?_⟩
  rw [hZ x.1]

  have e1 : (Scheme.Modules.pullback (pullback.fst (pullback.snd f f) x.1)).obj
        ((Scheme.Modules.pullback (L.mulRight f (idPoint f))).obj 𝓛) ≅
      (Scheme.Modules.pullback (sliceIso t x).hom).obj ((Scheme.Modules.pullback (L.mulRight t x)).obj 𝓛) :=
    pullbackCompObjIso _ _ 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (sliceIso_hom_mulRight L t x).symm).app 𝓛 ≪≫
      (pullbackCompObjIso _ _ 𝓛).symm
  have e2 : (Scheme.Modules.pullback (pullback.fst (pullback.snd f f) x.1)).obj
        ((Scheme.Modules.pullback (pullback.fst f f)).obj 𝓛) ≅
      (Scheme.Modules.pullback (sliceIso t x).hom).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) :=
    pullbackCompObjIso _ _ 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (sliceIso_hom_fst t x).symm).app 𝓛 ≪≫
      (pullbackCompObjIso _ _ 𝓛).symm
  rw [locallyIsoOver_congr _ e1 e2, ← sliceIso_hom_snd t x]
  exact locallyIsoOver_iff_of_iso (pullback.snd f t) (sliceIso t x) _ _

end StabilizerClosedSubscheme

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [IsProper f] [Flat f] [GeometricallyIntegral f] (L : RelativeGroupLaw R f)
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (KL : Scheme.{u}) (ι : KL ⟶ A), IsClosedImmersion ι ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
        (∃ k : T ⟶ KL, k ≫ ι = x.1) ↔ L.IsInStabilizer 𝓛 t x :=
  StabilizerClosedSubscheme.main L hH0 𝓛 h𝓛
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer
    {R : Type u} [CommRing R] [IsNoetherianRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [IsProper f] [Flat f] [GeometricallyIntegral f] (L : RelativeGroupLaw R f)
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (KL : Scheme.{u}) (ι : KL ⟶ A), IsClosedImmersion ι ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
        (∃ k : T ⟶ KL, k ≫ ι = x.1) ↔ L.IsInStabilizer 𝓛 t x := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer.solution
end
