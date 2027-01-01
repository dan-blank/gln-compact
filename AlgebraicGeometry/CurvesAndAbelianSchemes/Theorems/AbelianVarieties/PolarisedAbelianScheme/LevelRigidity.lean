import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.AutomorphismFiniteOrderSmall
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

universe u

namespace PolarisedLevelRigidity

lemma map_finComb {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
    (Φ : SchemeHomOver t f → SchemeHomOver t f) (hΦ : ∀ x y, Φ (L.mul t x y) = L.mul t (Φ x) (Φ y))
    {m : ℕ} (x : Fin m → SchemeHomOver t f) (c : Fin m → ℕ) :
    Φ (L.finComb t x c) = L.finComb t (Φ ∘ x) c := by
  let := L.pointGroup t
  have hone : Φ 1 = 1 := by
    have h := hΦ 1 1
    change Φ (1 * 1) = Φ 1 * Φ 1 at h
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  let Φ' : SchemeHomOver t f →* SchemeHomOver t f := { toFun := Φ, map_one' := hone, map_mul' := hΦ }
  change Φ' (List.ofFn fun i => x i ^ c i).prod = (List.ofFn fun i => (Φ ∘ x) i ^ c i).prod
  rw [map_list_prod, List.map_ofFn]
  refine congrArg (fun l => List.prod (List.ofFn l)) (funext fun i => ?_)
  change Φ' (x i ^ c i) = (Φ' (x i)) ^ c i
  exact map_pow Φ' _ _

end PolarisedLevelRigidity

open PolarisedLevelRigidity in
theorem main
    {g d n : ℕ} (hn : 3 ≤ n) {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (hn' : IsUnit ((n : ℕ) : S'))
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (g₁ g₂ : u'.A ⟶ u.A)
    (h₁ : CategoryTheory.IsPullback g₁ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₁mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₁ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₁, by rw [Category.assoc, h₁.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₁, by rw [Category.assoc, h₁.w, ← Category.assoc, y.2]⟩).1)
    (h₁P : ∀ i, (u'.P i).1 ≫ g₁ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₁pol : Nonempty ((Scheme.Modules.pullback g₁).obj u.pol ≅ u'.pol))
    (h₂ : CategoryTheory.IsPullback g₂ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₂mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₂ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, y.2]⟩).1)
    (h₂P : ∀ i, (u'.P i).1 ≫ g₂ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₂pol : Nonempty ((Scheme.Modules.pullback g₂).obj u.pol ≅ u'.pol)) :
    g₁ = g₂ := by

  set ε : u'.A ⟶ u'.A := h₁.lift g₂ u'.f h₂.w with hεdef
  have hε₁ : ε ≫ g₁ = g₂ := h₁.lift_fst _ _ _
  have hεf : ε ≫ u'.f = u'.f := h₁.lift_snd _ _ _
  clear_value ε

  suffices hε : ε = 𝟙 _ by rw [← hε₁, hε, Category.id_comp]
  let σ : SchemeHomOver u'.f u'.f := ⟨ε, hεf⟩
  suffices hσ1 : σ = schemeHomOverId u'.f from congrArg Subtype.val hσ1

  have hσiso : IsIso σ.1 := by
    refine ⟨⟨h₂.lift g₁ u'.f h₁.w, ?_, ?_⟩⟩
    · refine h₂.hom_ext ?_ ?_
      · rw [Category.assoc, h₂.lift_fst, hε₁, Category.id_comp]
      · rw [Category.assoc, h₂.lift_snd, hεf, Category.id_comp]
    · refine h₁.hom_ext ?_ ?_
      · rw [Category.assoc, hε₁, h₂.lift_fst, Category.id_comp]
      · rw [Category.assoc, hεf, h₂.lift_snd, Category.id_comp]

  have hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t u'.f),
      NeronModelInfra.schemeHomOverComp (u'.L.mul t x y) σ =
        u'.L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ) := by
    intro T t x y
    apply Subtype.ext
    change (u'.L.mul t x y).1 ≫ ε = (u'.L.mul t ⟨x.1 ≫ ε, _⟩ ⟨y.1 ≫ ε, _⟩).1
    refine h₁.hom_ext ?_ ?_
    · rw [Category.assoc, hε₁, h₂mul, h₁mul]
      congr 2 <;> apply Subtype.ext <;> simp only [Category.assoc, hε₁]
    · rw [Category.assoc, hεf, (u'.L.mul t x y).2, (u'.L.mul t _ _).2]

  have hP : ∀ i, (u'.P i).1 ≫ ε = (u'.P i).1 := by
    intro i
    refine h₁.hom_ext ?_ ?_
    · rw [Category.assoc, hε₁, h₂P, h₁P]
    · rw [Category.assoc, hεf]

  obtain ⟨e₁⟩ := h₁pol
  obtain ⟨e₂⟩ := h₂pol
  have hpolσ : Nonempty ((Scheme.Modules.pullback σ.1).obj u'.pol ≅ u'.pol) :=
    ⟨(Scheme.Modules.pullback ε).mapIso e₁.symm ≪≫ (Scheme.Modules.pullbackComp ε g₁).app u.pol ≪≫
      (Scheme.Modules.pullbackCongr hε₁).app u.pol ≪≫ e₂⟩
  have hord := AlgebraicGeometry.PolarisedAbelianScheme.exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_small
    u' σ hσiso hσ (fun s => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (u'.f ⁻¹ᵁ ⊤).ι).mapIso hpolσ.some⟩⟩)
  obtain ⟨m, hm, hordm⟩ := hord

  refine GoodReductionJacobian.AbelianSchemePropertyBundle.eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_isUnit_of_three_le
    u'.bundle u'.L n hn hn' σ hσ m hm hordm ?_

  intro k _ _ ι x hx
  obtain ⟨sk, rfl⟩ : ∃ sk : S' →+* k, ι = Spec.map (CommRingCat.ofHom sk) :=
    ⟨(Spec.preimage ι).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  obtain ⟨c, hc⟩ := u'.P_span k sk x hx
  rw [← hc, map_finComb u'.L _ (fun y => NeronModelInfra.schemeHomOverComp y σ) (hσ _)]
  congr 1
  funext i
  apply Subtype.ext
  change (Spec.map (CommRingCat.ofHom sk) ≫ (u'.P i).1) ≫ ε = Spec.map (CommRingCat.ofHom sk) ≫ (u'.P i).1
  rw [Category.assoc, hP i]

theorem solution
    {g d n : ℕ} (hn : 3 ≤ n) {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (hn' : IsUnit ((n : ℕ) : S'))
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (g₁ g₂ : u'.A ⟶ u.A)
    (h₁ : CategoryTheory.IsPullback g₁ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₁mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₁ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₁, by rw [Category.assoc, h₁.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₁, by rw [Category.assoc, h₁.w, ← Category.assoc, y.2]⟩).1)
    (h₁P : ∀ i, (u'.P i).1 ≫ g₁ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₁pol : Nonempty ((Scheme.Modules.pullback g₁).obj u.pol ≅ u'.pol))
    (h₂ : CategoryTheory.IsPullback g₂ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₂mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₂ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, y.2]⟩).1)
    (h₂P : ∀ i, (u'.P i).1 ≫ g₂ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₂pol : Nonempty ((Scheme.Modules.pullback g₂).obj u.pol ≅ u'.pol)) :
    g₁ = g₂ :=
  main hn φ hn' u u' g₁ g₂ h₁ h₁mul h₁P h₁pol h₂ h₂mul h₂P h₂pol
end S_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (hn' : IsUnit ((n : ℕ) : S'))
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (g₁ g₂ : u'.A ⟶ u.A)
    (h₁ : CategoryTheory.IsPullback g₁ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₁mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₁ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₁, by rw [Category.assoc, h₁.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₁, by rw [Category.assoc, h₁.w, ← Category.assoc, y.2]⟩).1)
    (h₁P : ∀ i, (u'.P i).1 ≫ g₁ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₁pol : Nonempty ((Scheme.Modules.pullback g₁).obj u.pol ≅ u'.pol))
    (h₂ : CategoryTheory.IsPullback g₂ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₂mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₂ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, y.2]⟩).1)
    (h₂P : ∀ i, (u'.P i).1 ≫ g₂ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₂pol : Nonempty ((Scheme.Modules.pullback g₂).obj u.pol ≅ u'.pol)) :
    g₁ = g₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le.solution
end
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_hom_eq_id_of_three_le


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace

noncomputable section

namespace RigLoc

variable {g d n : ℕ}

theorem mul_val_congr {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (ht : t₁ = t₂) (P₁ Q₁ : SchemeHomOver t₁ f)
    (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst ht
  cases Subtype.ext hP
  cases Subtype.ext hQ
  rfl

def shrinkTo {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    {U : (Spec (CommRingCat.of S)).Opens} {V : A.Opens} (hV : V ≤ f ⁻¹ᵁ U) (M M' : A.Modules)
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M') :
    (Scheme.Modules.pullback V.ι).obj M ≅ (Scheme.Modules.pullback V.ι).obj M' := by
  have hι : A.homOfLE hV ≫ (f ⁻¹ᵁ U).ι = V.ι := Scheme.homOfLE_ι _ _
  refine (Scheme.Modules.pullbackCongr hι.symm).app M ≪≫ ((Scheme.Modules.pullbackComp _ _).app M).symm ≪≫
    (Scheme.Modules.pullback (A.homOfLE hV)).mapIso e ≪≫ ((Scheme.Modules.pullbackComp _ _).app M') ≪≫
    (Scheme.Modules.pullbackCongr hι).app M'

theorem comp_eq_of_basicOpen (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (e : u.A ≅ u.A) (he : e.hom ≫ u.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (u.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (u.P i).1)
    (U : (Spec (CommRingCat.of S)).Opens)
    (eU : (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback e.hom).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)
    (r : S) (hrU : (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum S)) ⊆ (U : Set ↥(Spec (CommRingCat.of S))))
    (ur : PolarisedAbelianScheme g d n (Localization.Away r)) (gA : ur.A ⟶ u.A)
    (hg : IsPullback gA ur.f u.f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))))
    (hgmul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (Localization.Away r))) (x y : SchemeHomOver t' ur.f),
      (ur.L.mul t' x y).1 ≫ gA =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))))
          ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1)
    (hgP : ∀ i, (ur.P i).1 ≫ gA = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r))) ≫ (u.P i).1)
    (hgpol : (Scheme.Modules.pullback gA).obj u.pol ≅ ur.pol) :
    gA ≫ e.hom = gA := by
  set φ := algebraMap S (Localization.Away r) with hφ
  have hunit : IsUnit ((n : ℕ) : Localization.Away r) := by
    simpa using hn'.map (algebraMap S (Localization.Away r))

  have hsqe : IsPullback e.hom u.f u.f (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
  have h₁ : IsPullback (gA ≫ e.hom) ur.f u.f (Spec.map (CommRingCat.ofHom φ)) := by
    simpa using hg.paste_horiz hsqe
  have hw' : (gA ≫ e.hom) ≫ u.f = ur.f ≫ Spec.map (CommRingCat.ofHom φ) := h₁.w
  have h₁mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of (Localization.Away r))) (x y : SchemeHomOver t' ur.f),
      (ur.L.mul t' x y).1 ≫ (gA ≫ e.hom) =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ (gA ≫ e.hom), by rw [Category.assoc, hw', ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ (gA ≫ e.hom), by rw [Category.assoc, hw', ← Category.assoc, y.2]⟩).1 := by
    intro T t' x y
    rw [← Category.assoc, hgmul t' x y, hmul]
    apply mul_val_congr u.L rfl <;> simp
  have h₁P : ∀ i, (ur.P i).1 ≫ (gA ≫ e.hom) = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1 := by
    intro i
    rw [← Category.assoc, hgP i, Category.assoc, hP i]

  have : IsOpenImmersion gA := MorphismProperty.of_isPullback hg.flip inferInstance
  let V : u.A.Opens := gA.opensRange
  have hVU : V ≤ u.f ⁻¹ᵁ U := by
    rintro x ⟨y, rfl⟩
    show u.f.base (gA.base y) ∈ U
    apply hrU
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
    refine ⟨ur.f.base y, ?_⟩
    have := congr($(hg.w).base y)
    have h__af := this.symm
    simp at h__af
    exact h__af
  have eV := shrinkTo hVU _ _ eU
  let j := gA.isoOpensRange
  have hj : j.hom ≫ V.ι = gA := gA.isoOpensRange_hom_ι
  have h₁pol : Nonempty ((Scheme.Modules.pullback (gA ≫ e.hom)).obj u.pol ≅ ur.pol) := by
    refine ⟨((Scheme.Modules.pullbackComp gA e.hom).app u.pol).symm ≪≫ ?_ ≪≫ hgpol⟩
    refine (Scheme.Modules.pullbackCongr hj.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp j.hom V.ι).app _).symm ≪≫
      (Scheme.Modules.pullback j.hom).mapIso eV ≪≫ (Scheme.Modules.pullbackComp j.hom V.ι).app _ ≪≫
      (Scheme.Modules.pullbackCongr hj).app _
  exact AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le hn φ hunit u ur
    (gA ≫ e.hom) gA h₁ h₁mul h₁P h₁pol hg hgmul hgP ⟨hgpol⟩

theorem hom_eq_id (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (e : u.A ≅ u.A) (he : e.hom ≫ u.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (u.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (u.P i).1)
    (polarization_condition : ∀ p : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback e.hom).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    e.hom = 𝟙 u.A := by
  classical

  have step : ∀ p : ↥(Spec (CommRingCat.of S)), ∃ (V : u.A.Opens), u.f.base ⁻¹' {p} ⊆ (V : Set u.A) ∧ V.ι ≫ e.hom = V.ι := by
    intro p
    obtain ⟨U, hpU, ⟨eU⟩⟩ := polarization_condition p
    obtain ⟨_, ⟨r, rfl⟩, hpr, hrU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU U.isOpen
    obtain ⟨ur, gA, hg, hgmul, hgP, ⟨hgpol⟩⟩ :=
      AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (algebraMap S (Localization.Away r)) u
    have key := comp_eq_of_basicOpen hn hn' u e he hmul hP U eU r hrU ur gA hg hgmul hgP hgpol
    have : IsOpenImmersion gA := MorphismProperty.of_isPullback hg.flip inferInstance
    refine ⟨gA.opensRange, ?_, ?_⟩
    ·
      intro x hx
      have hx' : u.f.base x = p := hx
      have hp' : p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))).base := by
        have hrange := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
        change p ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away r)))
        rw [hrange]; exact hpr
      obtain ⟨y, hy⟩ := hp'
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := u.f)
        (g := Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away r)))) x y (by rw [hx', hy])
      refine ⟨hg.isoPullback.inv.base z, ?_⟩
      show (hg.isoPullback.inv ≫ gA).base z = x
      rw [hg.isoPullback_inv_fst]; exact hz
    · rw [← gA.isoOpensRange_inv_comp, Category.assoc, key]
  choose V hV hVe using step
  have hcov : IsOpenCover V := by
    rw [IsOpenCover, eq_top_iff]
    rintro x -
    exact Opens.mem_iSup.mpr ⟨u.f.base x, hV _ rfl⟩
  refine Scheme.Cover.hom_ext (u.A.openCoverOfIsOpenCover V hcov) e.hom (𝟙 _) fun p => ?_
  show (V p).ι ≫ e.hom = (V p).ι ≫ 𝟙 _
  rw [Category.comp_id, hVe]

end RigLoc

end

open RigLoc in
theorem solution
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (e : u.A ≅ u.A) (he : e.hom ≫ u.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (u.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (u.P i).1)
    (polarization_condition : ∀ p : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback e.hom).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    e.hom = 𝟙 u.A :=
  hom_eq_id hn hn' u e he hmul hP polarization_condition
end S_AlgebraicGeometry_PolarisedAbelianScheme_iso_hom_eq_id_of_three_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian open AlgebraicGeometry.PolarisedAbelianScheme hiding eq_of_isPullback_of_isPullback_of_three_le exists_isPullback

theorem AlgebraicGeometry.PolarisedAbelianScheme.iso_hom_eq_id_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (e : u.A ≅ u.A) (he : e.hom ≫ u.f = u.f)
    (hmul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u.f),
      (u.L.mul t x y).1 ≫ e.hom =
        (u.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
          ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1)
    (hP : ∀ i, (u.P i).1 ≫ e.hom = (u.P i).1)
    (polarization_condition : ∀ p : ↥(Spec (CommRingCat.of S)), ∃ U : (Spec (CommRingCat.of S)).Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback e.hom).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    e.hom = 𝟙 u.A := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_hom_eq_id_of_three_le.solution
end
