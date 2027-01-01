import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionsFiniteProjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionsBaseChange
namespace FermatProofs.S_Module_exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite


universe u

open scoped TensorProduct

theorem solution
    {S : Type u} [CommRing S] (P : Type u) [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]
    (p : PrimeSpectrum S) :
    ∃ r : S, r ∉ p.asIdeal ∧
      ∀ (S' : Type u) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S'],
        ∃ m : ℕ, Nonempty (Module.Basis (Fin m) S' (S' ⊗[S] P)) := by
  classical
  have hfp : Module.FinitePresentation S P := Module.finitePresentation_of_projective S P
  have hfin : Module.Finite (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl P) :=
    Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl P)
  have hfree : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl P) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree', -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl P)
    (Localization.AtPrime p.asIdeal)
  refine ⟨r, hr, fun S' _ _ _ => ?_⟩
  let A := Localization (Submonoid.powers r)
  have : Module.Free A (A ⊗[S] P) :=
    Module.Free.of_equiv (IsLocalizedModule.isBaseChange (Submonoid.powers r) A
      (LocalizedModule.mkLinearMap (Submonoid.powers r) P)).equiv.symm
  let e : A ≃ₐ[S] S' := Localization.algEquiv (Submonoid.powers r) S'
  let : Algebra A S' := (e : A →+* S').toAlgebra
  have : IsScalarTower S A S' :=
    IsScalarTower.of_algebraMap_eq fun s => (e.commutes s).symm
  have : Module.Free S' (S' ⊗[A] (A ⊗[S] P)) := inferInstance
  have : Module.Free S' (S' ⊗[S] P) :=
    Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange S A S' S' P)
  rcases subsingleton_or_nontrivial S' with h | h
  · have : Subsingleton (S' ⊗[S] P) := Module.subsingleton S' _
    exact ⟨0, ⟨Module.Basis.empty _⟩⟩
  · exact ⟨_, ⟨Module.finBasis S' (S' ⊗[S] P)⟩⟩
end S_Module_exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite
end FermatProofs
section


universe u

open scoped TensorProduct

theorem Module.exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite
    {S : Type u} [CommRing S] (P : Type u) [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]
    (p : PrimeSpectrum S) :
    ∃ r : S, r ∉ p.asIdeal ∧
      ∀ (S' : Type u) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S'],
        ∃ m : ℕ, Nonempty (Module.Basis (Fin m) S' (S' ⊗[S] P)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_sections_finite_projective_and_isSectionBasisOn_pullback_type0


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace SectionBasisBaseChange

variable {S : Type} [CommRing S] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of S))

theorem isSectionBasisOn_iff_bijective_linearCombination (M : X.Modules) (V : X.Opens) {m : ℕ} (σ : Fin m → Γ(M, V)) :
    letI : Module S Γ(M, V) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appLE ⊤ V le_top).hom
    Scheme.Modules.IsSectionBasisOn f M V σ ↔ Function.Bijective (Fintype.linearCombination S σ) := by
  let : Module S Γ(M, V) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appLE ⊤ V le_top).hom
  unfold Scheme.Modules.IsSectionBasisOn
  have : (fun c : Fin m → S => ∑ i, ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • σ i) =
      ⇑(Fintype.linearCombination S σ) := by
    funext c; rw [Fintype.linearCombination_apply]; rfl
  rw [this]

theorem appLE_top_eq_appTop : f.appLE ⊤ ⊤ le_top = f.appTop := by
  simp [Scheme.Hom.appLE, Scheme.Hom.appTop]

theorem isSectionBasis_iff_bijective_linearCombination (M : X.Modules) {m : ℕ} (σ : Fin m → Γ(M, ⊤)) :
    letI : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
    Scheme.Modules.IsSectionBasis f M σ ↔ Function.Bijective (Fintype.linearCombination S σ) := by
  let : Module S Γ(M, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
  unfold Scheme.Modules.IsSectionBasis Scheme.Modules.IsSectionBasisOn
  have : (fun c : Fin m → S => ∑ i, ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom (c i))) • σ i) =
      ⇑(Fintype.linearCombination S σ) := by
    funext c; rw [Fintype.linearCombination_apply, appLE_top_eq_appTop]; rfl
  rw [this]

end SectionBasisBaseChange

theorem solution
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f) :
    (letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
     Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤)) ∧
    (∀ s : ↥(Spec (CommRingCat.of S)), ∃ r : S, r ∉ s.asIdeal ∧
      ∀ (S' : Type) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S']
        (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
        IsPullback gA f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) →
        ∃ (m : ℕ) (σ' : Fin m → Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤)),
          Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤) σ') ∧
    (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
        (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
        IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
        Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
          (fun i => Scheme.Modules.pullbackLocalSection gA (σ i))) ∧
    (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k), Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk = m) := by
  have hfp := GoodReductionJacobian.AbelianSchemePropertyBundle.finite_projective_sections_of_closedImmersion_universe_zero L hA 𝓛 hinv hva
  have hbc := @GoodReductionJacobian.AbelianSchemePropertyBundle.exists_linearEquiv_tensor_sections_pullback_universe_zero S _ A f L hA 𝓛 hinv hva

  have mkBasis : ∀ {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {m : ℕ} (v : Fin m → M),
      Function.Bijective (Fintype.linearCombination R v) → ∃ b : Module.Basis (Fin m) R M, ∀ i, b i = v i := by
    intro R _ M _ _ m v hv
    classical
    refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination R v) hv).symm, fun i => ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    simp only [LinearEquiv.symm_symm]
    show Fintype.linearCombination R v (Pi.single i 1) = v i
    rw [Fintype.linearCombination_apply]
    simp [Pi.single_apply]
  have partC : ∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
        (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
        IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
        Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
          (fun i => Scheme.Modules.pullbackLocalSection gA (σ i)) := by
      intro m σ hσ S' _ φ A' f' gA hg
      classical
      let : Algebra S S' := φ.toAlgebra
      let instM : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
      let instM' : Module S' Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤) :=
        Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appLE ⊤ (gA ⁻¹ᵁ ⊤) le_top).hom
      obtain ⟨e, he⟩ := hbc S' φ A' f' gA hg
      have hσ' : Function.Bijective (Fintype.linearCombination S σ) :=
        (SectionBasisBaseChange.isSectionBasis_iff_bijective_linearCombination f 𝓛 σ).mp hσ
      let eσ : (Fin m → S) ≃ₗ[S] Γ(𝓛, ⊤) := LinearEquiv.ofBijective (Fintype.linearCombination S σ) hσ'
      let b : Module.Basis (Fin m) S Γ(𝓛, ⊤) := Module.Basis.ofEquivFun eσ.symm
      have hb : ∀ i, b i = σ i := by
        intro i
        rw [Module.Basis.coe_ofEquivFun]
        simp only [LinearEquiv.symm_symm]
        show Fintype.linearCombination S σ (Pi.single i 1) = σ i
        rw [Fintype.linearCombination_apply]
        simp [Pi.single_apply]
      let b' : Module.Basis (Fin m) S' Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤) :=
        (Algebra.TensorProduct.basis S' b).map e
      have hb' : ∀ i, b' i = Scheme.Modules.pullbackLocalSection gA (σ i) := by
        intro i
        simp only [b', Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hb]
        rw [he, one_smul]
      rw [SectionBasisBaseChange.isSectionBasisOn_iff_bijective_linearCombination]
      have : ⇑(Fintype.linearCombination S' (fun i => Scheme.Modules.pullbackLocalSection gA (σ i))) = ⇑b'.equivFun.symm := by
        funext c
        rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
        simp only [hb']
      rw [this]
      exact b'.equivFun.symm.bijective

  refine ⟨hfp, ?_, partC, ?_⟩
  ·
    intro s
    let instM : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
    have : Module.Finite S Γ(𝓛, ⊤) := hfp.1
    have : Module.Projective S Γ(𝓛, ⊤) := hfp.2
    obtain ⟨r, hr, hfree⟩ := Module.exists_away_forall_nonempty_basis_tensorProduct_of_projective_of_finite Γ(𝓛, ⊤) s
    refine ⟨r, hr, fun S' _ _ _ A' f' gA hg => ?_⟩
    classical
    let instM' : Module S' Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S')).inv ≫ f'.appLE ⊤ (gA ⁻¹ᵁ ⊤) le_top).hom
    obtain ⟨m, ⟨b⟩⟩ := hfree S'
    have hbc' := hbc S' (algebraMap S S') A' f' gA hg

    obtain ⟨e₀, -⟩ := hbc'
    have hAlg : (algebraMap S S').toAlgebra = ‹Algebra S S'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e : S' ⊗[S] Γ(𝓛, ⊤) ≃ₗ[S'] Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤) := hAlg ▸ e₀
    let b' : Module.Basis (Fin m) S' Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤) := b.map e
    refine ⟨m, fun i => b' i, ?_⟩
    rw [SectionBasisBaseChange.isSectionBasisOn_iff_bijective_linearCombination]
    have : ⇑(Fintype.linearCombination S' (fun i => b' i)) = ⇑b'.equivFun.symm := by
      funext c
      rw [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
    rw [this]
    exact b'.equivFun.symm.bijective
  ·
    intro m σ hσ k _ _ sk
    classical
    have h := partC σ hσ k sk (pullback f (Spec.map (CommRingCat.ofHom sk))) (pullback.snd _ _) (pullback.fst _ _)
      (IsPullback.of_hasPullback _ _)
    rw [SectionBasisBaseChange.isSectionBasisOn_iff_bijective_linearCombination] at h
    let instK : Module k Γ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj 𝓛,
        (pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤ ((pullback.fst f (Spec.map (CommRingCat.ofHom sk))) ⁻¹ᵁ ⊤) le_top).hom
    obtain ⟨bk, -⟩ := mkBasis _ h
    unfold Scheme.Modules.geomFibreH0Finrank
    have := Module.finrank_eq_card_basis bk
    simp only [Fintype.card_fin] at this
    exact this
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_sections_finite_projective_and_isSectionBasisOn_pullback_type0
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f) :
    (letI : Module S Γ(𝓛, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ f.appTop).hom
     Module.Finite S Γ(𝓛, ⊤) ∧ Module.Projective S Γ(𝓛, ⊤)) ∧
    (∀ s : ↥(Spec (CommRingCat.of S)), ∃ r : S, r ∉ s.asIdeal ∧
      ∀ (S' : Type) [CommRing S'] [Algebra S S'] [IsLocalization.Away r S']
        (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
        IsPullback gA f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) →
        ∃ (m : ℕ) (σ' : Fin m → Γ((Scheme.Modules.pullback gA).obj 𝓛, gA ⁻¹ᵁ ⊤)),
          Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤) σ') ∧
    (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (S' : Type) [CommRing S'] (φ : S →+* S')
        (A' : Scheme) (f' : A' ⟶ Spec (CommRingCat.of S')) (gA : A' ⟶ A),
        IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)) →
        Scheme.Modules.IsSectionBasisOn f' ((Scheme.Modules.pullback gA).obj 𝓛) (gA ⁻¹ᵁ ⊤)
          (fun i => Scheme.Modules.pullbackLocalSection gA (σ i))) ∧
    (∀ {m : ℕ} (σ : Fin m → Γ(𝓛, ⊤)), Scheme.Modules.IsSectionBasis f 𝓛 σ →
      ∀ (k : Type) [Field k] [IsAlgClosed k] (sk : S →+* k), Scheme.Modules.geomFibreH0Finrank f 𝓛 k sk = m) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_sections_finite_projective_and_isSectionBasisOn_pullback_type0.solution
end
