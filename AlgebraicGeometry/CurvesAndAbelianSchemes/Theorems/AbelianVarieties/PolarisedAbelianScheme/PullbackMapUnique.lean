import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.AutomorphismFiniteOrderSmall
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le_of_locally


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
theorem mainLocal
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
    (h₁pol : (∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g₁).obj u.pol) ≅
          (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj (u'.pol))))
    (h₂ : CategoryTheory.IsPullback g₂ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₂mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₂ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, y.2]⟩).1)
    (h₂P : ∀ i, (u'.P i).1 ≫ g₂ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₂pol : (∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g₂).obj u.pol) ≅
          (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj (u'.pol)))) :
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

  have hpolloc : ∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj u'.pol) ≅
        (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj u'.pol) := by
    intro s
    obtain ⟨U₁, hs₁, ⟨i₁⟩⟩ := h₁pol s
    obtain ⟨U₂, hs₂, ⟨i₂⟩⟩ := h₂pol s
    refine ⟨U₁ ⊓ U₂, ⟨hs₁, hs₂⟩, ⟨?_⟩⟩

    let W : u'.A.Opens := u'.f ⁻¹ᵁ (U₁ ⊓ U₂)
    have hW₁ : W ≤ u'.f ⁻¹ᵁ U₁ := fun x hx => hx.1
    have hW₂ : W ≤ u'.f ⁻¹ᵁ U₂ := fun x hx => hx.2

    have restr : ∀ (V : u'.A.Opens) (hWV : W ≤ V) (M N : u'.A.Modules)
        (i : (Scheme.Modules.pullback V.ι).obj M ≅ (Scheme.Modules.pullback V.ι).obj N),
        ((Scheme.Modules.pullback W.ι).obj M ≅ (Scheme.Modules.pullback W.ι).obj N) := by
      intro V hWV M N i
      refine ((Scheme.Modules.pullbackCongr (u'.A.homOfLE_ι hWV)).app M).symm ≪≫
        ((Scheme.Modules.pullbackComp (u'.A.homOfLE hWV) V.ι).app M).symm ≪≫
        (Scheme.Modules.pullback (u'.A.homOfLE hWV)).mapIso i ≪≫
        (Scheme.Modules.pullbackComp (u'.A.homOfLE hWV) V.ι).app N ≪≫
        (Scheme.Modules.pullbackCongr (u'.A.homOfLE_ι hWV)).app N
    have j₁ := restr _ hW₁ _ _ i₁
    have j₂ := restr _ hW₂ _ _ i₂

    have hεW : W ≤ ε ⁻¹ᵁ W := by
      intro x hx
      change (ε ≫ u'.f).base x ∈ U₁ ⊓ U₂
      rw [hεf]; exact hx
    let εW := Scheme.Hom.resLE ε W W hεW
    have hεWι : εW ≫ W.ι = W.ι ≫ ε := Scheme.Hom.resLE_comp_ι ε hεW

    have swap : ∀ M : u'.A.Modules, (Scheme.Modules.pullback W.ι).obj ((Scheme.Modules.pullback ε).obj M) ≅
        (Scheme.Modules.pullback εW).obj ((Scheme.Modules.pullback W.ι).obj M) := fun M =>
      (Scheme.Modules.pullbackComp W.ι ε).app M ≪≫ ((Scheme.Modules.pullbackCongr hεWι).app M).symm ≪≫
        ((Scheme.Modules.pullbackComp εW W.ι).app M).symm
    exact swap u'.pol ≪≫ (Scheme.Modules.pullback εW).mapIso j₁.symm ≪≫ (swap _).symm ≪≫
      (Scheme.Modules.pullback W.ι).mapIso ((Scheme.Modules.pullbackComp ε g₁).app u.pol ≪≫
        (Scheme.Modules.pullbackCongr hε₁).app u.pol) ≪≫ j₂
  have hord := AlgebraicGeometry.PolarisedAbelianScheme.exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_small
    u' σ hσiso hσ hpolloc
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
    (h₁pol : (∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g₁).obj u.pol) ≅
          (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj (u'.pol))))
    (h₂ : CategoryTheory.IsPullback g₂ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₂mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₂ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, y.2]⟩).1)
    (h₂P : ∀ i, (u'.P i).1 ≫ g₂ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₂pol : (∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g₂).obj u.pol) ≅
          (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj (u'.pol)))) :
    g₁ = g₂ :=
  mainLocal hn φ hn' u u' g₁ g₂ h₁ h₁mul h₁P h₁pol h₂ h₂mul h₂P h₂pol
end S_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le_of_locally
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.eq_of_isPullback_of_isPullback_of_three_le_of_locally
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
    (h₁pol : (∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g₁).obj u.pol) ≅
          (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj (u'.pol))))
    (h₂ : CategoryTheory.IsPullback g₂ u'.f u.f (Spec.map (CommRingCat.ofHom φ)))
    (h₂mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (x y : SchemeHomOver t' u'.f),
      (u'.L.mul t' x y).1 ≫ g₂ =
        (u.L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ g₂, by rw [Category.assoc, h₂.w, ← Category.assoc, y.2]⟩).1)
    (h₂P : ∀ i, (u'.P i).1 ≫ g₂ = Spec.map (CommRingCat.ofHom φ) ≫ (u.P i).1)
    (h₂pol : (∀ s : ↥(Spec (CommRingCat.of S')), ∃ U : (Spec (CommRingCat.of S')).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g₂).obj u.pol) ≅
          (Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).obj (u'.pol)))) :
    g₁ = g₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_eq_of_isPullback_of_isPullback_of_three_le_of_locally.solution
end
