import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FiniteOfProperFiniteFibres
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.ClosedPointsCorrespondence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelSubgroupScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TorsionTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.CechVanishingOfNontrivialOnKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TorsionNontrivialOnSubvariety
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace KFiniteOfChi

theorem mem_kernelPts_tensor (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (𝓛 Q : A.Modules) (hQ : InPicZero f L Q)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hx : x ∈ kernelPts f L 𝓛) :
    x ∈ kernelPts f L (𝓛 ⊗ Q) := by
  obtain ⟨e⟩ := (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L 𝓛 x).mp hx
  obtain ⟨eQ⟩ := hQ.2 x
  exact (mem_kernelPts_iff_nonempty_pullback_translate_iso k f L (𝓛 ⊗ Q) x).mpr
    ⟨Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ tensorIso e eQ⟩

end KFiniteOfChi

open KFiniteOfChi in

theorem kernelPts_finite_of_eulerChar_ne_zero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝒦 : A.OrderedAffineCover) (hχ : (OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦 ≠ 0) :
    (kernelPts f L 𝓛).Finite := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have hc : L.IsCommutative := hA.isCommutative L
  by_contra hinf

  obtain ⟨K', ι', hι', LK, hhom, hrep⟩ :=
    AbelianSchemePropertyBundle.exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed
      k f hA L hc 𝓛 h𝓛
  have := hι'

  have hpts : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      (∃ κ : Spec (CommRingCat.of k) ⟶ K', κ ≫ ι' = x.1) ↔ x ∈ kernelPts f L 𝓛 := by
    intro x
    rw [hrep k (𝟙 _) x, locIsoOnBase_iff_nonempty_iso_of_field,
      mem_kernelPts_iff_nonempty_pullback_sliceAt_mumfordBundle_iso_unit k f L 𝓛 h𝓛 x]

  obtain ⟨Y, i, LY, n, hi, hirr, hsm, hgi, hopen, hrange, hdimY, hhomY, hcommY, S, hS, hcoset⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
      k (f := ι' ≫ f) LK
  have := hi
  have := hsm

  have hn : 1 ≤ n := by
    by_contra hn0
    have hn0 : n = 0 := by omega

    have hKinf : Infinite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (ι' ≫ f)) := by
      by_contra hfinK
      rw [not_infinite_iff_finite] at hfinK
      apply hinf
      refine Set.Finite.subset (Set.finite_range (fun κ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (ι' ≫ f) =>
        (⟨κ.1 ≫ ι', by rw [Category.assoc, κ.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f))) ?_
      intro x hx
      obtain ⟨κ, hκ⟩ := (hpts x).mpr hx
      exact ⟨⟨κ, by rw [← x.2, ← hκ, Category.assoc]⟩, Subtype.ext hκ⟩

    have hYinf : Infinite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ ι' ≫ f)) := by
      by_contra hfinY
      rw [not_infinite_iff_finite] at hfinY
      have : Finite ↥S := hS.to_subtype
      have : Finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (ι' ≫ f)) := by
        refine Finite.of_surjective (fun p : ↥S × SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ ι' ≫ f) =>
          LK.mul (𝟙 _) p.1.1 (NeronModelInfra.schemeHomOverComp p.2 (⟨i, rfl⟩ : SchemeHomOver (i ≫ ι' ≫ f) (ι' ≫ f)))) ?_
        intro x
        obtain ⟨s, hs, a, ha⟩ := hcoset x
        exact ⟨(⟨s, hs⟩, a), ha.symm⟩
      exact not_finite (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (ι' ≫ f))

    obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ ι' ≫ f))
    have hinj := (eq_of_base_closedPoint_eq_and_exists_base_closedPoint_eq_and_isClosed_of_isAlgClosed k (i ≫ ι' ≫ f)).1
    have hpne : y₁.1.base (IsLocalRing.closedPoint k) ≠ y₂.1.base (IsLocalRing.closedPoint k) :=
      fun h => hy (Subtype.ext (hinj y₁.1 y₂.1 y₁.2 y₂.2 h))

    have hcl : ∀ p : ↥Y, closure ({p} : Set ↥Y) = Set.univ := by
      intro p
      by_contra hp
      have h := IsIrreducible.topologicalKrullDim_add_one_le_of_isClosed_of_ne
        (IrreducibleSpace.isIrreducible_univ ↥Y) isClosed_closure (Set.subset_univ _) hp
      have huniv : topologicalKrullDim (Set.univ : Set ↥Y) = topologicalKrullDim ↥Y :=
        IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ ↥Y).isHomeomorph
      rw [huniv, hdimY, hn0] at h
      have hne : topologicalKrullDim ↥(closure ({p} : Set ↥Y)) ≠ ⊥ := by
        rw [topologicalKrullDim, ne_eq, Order.krullDim_eq_bot_iff, not_isEmpty_iff]
        exact ⟨⟨closure {⟨p, subset_closure (Set.mem_singleton p)⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      revert h hne
      generalize topologicalKrullDim ↥(closure ({p} : Set ↥Y)) = e
      intro h hne
      induction e with
      | bot => exact hne rfl
      | coe e =>
        have : ((e + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h
        have := WithBot.coe_le_coe.mp this
        exact absurd this (by simp)
    apply hpne
    have h12 : y₂.1.base (IsLocalRing.closedPoint k) ⤳ y₁.1.base (IsLocalRing.closedPoint k) := by
      rw [specializes_iff_closure_subset, hcl, hcl]
    have h21 : y₁.1.base (IsLocalRing.closedPoint k) ⤳ y₂.1.base (IsLocalRing.closedPoint k) := by
      rw [specializes_iff_closure_subset, hcl, hcl]
    exact (h21.antisymm h12).eq

  let j : Y ⟶ A := i ≫ ι'
  have hjf : j ≫ f = i ≫ ι' ≫ f := Category.assoc _ _ _
  have : IsClosedImmersion j := inferInstance
  have hY : AbelianSchemePropertyBundle k (i ≫ ι' ≫ f) := by
    have : Smooth (i ≫ ι' ≫ f) := SmoothOfRelativeDimension.smooth n _
    have : ConnectedSpace ↥Y := inferInstance
    exact
      { smooth := inferInstance
        proper := inferInstance
        connectedFibres := fun s => by
          have : (i ≫ ι' ≫ f).base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
          rw [this]; exact isConnected_univ
        hasGroupLaw := ⟨LY⟩ }
  have hj : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t (i ≫ ι' ≫ f)),
      (LY.mul t P Q).1 ≫ j =
        (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1 := by
    intro T t P Q
    have h1 := congrArg Subtype.val (hhomY t P Q)
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h1
    have h2 := hhom t (NeronModelInfra.schemeHomOverComp P (⟨i, rfl⟩ : SchemeHomOver (i ≫ ι' ≫ f) (ι' ≫ f)))
      (NeronModelInfra.schemeHomOverComp Q (⟨i, rfl⟩ : SchemeHomOver (i ≫ ι' ≫ f) (ι' ≫ f)))
    rw [show (LY.mul t P Q).1 ≫ j = ((LY.mul t P Q).1 ≫ i) ≫ ι' from (Category.assoc _ _ _).symm, h1, h2]
    congr 2
  have hstab : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ ι' ≫ f),
      (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈
        kernelPts f L 𝓛 := by
    intro y
    exact (hpts _).mp ⟨y.1 ≫ i, (Category.assoc _ _ _)⟩

  obtain ⟨Q, hQ, ⟨m, hm, ⟨eQ⟩⟩, hQY⟩ :=
    exists_inPicZero_tensorPow_iso_unit_not_nonempty_pullback_iso_unit_of_isClosedImmersion k f L hA
      (i ≫ ι' ≫ f) j hjf LY hY hj n hn hdimY

  have hzero : ∀ N : A.Modules, Scheme.Modules.IsInvertible N →
      (∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) (i ≫ ι' ≫ f),
        (⟨y.1 ≫ j, by rw [Category.assoc, hjf, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) ∈ kernelPts f L N) →
      ¬ Nonempty ((Scheme.Modules.pullback j).obj N ≅ 𝟙_ Y.Modules) →
      (OModulePresheaf.ofModules f N).eulerChar 𝒦 = 0 := by
    intro N hN hst hne
    rw [OModulePresheaf.eulerChar_def]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [cechFinrank_eq_zero_of_forall_comp_mem_kernelPts_of_not_nonempty_pullback_iso_unit k f L hA
      (i ≫ ι' ≫ f) j hjf LY hY hj N hN hst hne 𝒦 x]
    simp
  by_cases htriv : Nonempty ((Scheme.Modules.pullback j).obj 𝓛 ≅ 𝟙_ Y.Modules)
  ·
    have h𝓛Q : Scheme.Modules.IsInvertible (𝓛 ⊗ Q) := h𝓛.tensor_monoidalV2 hQ.1
    have hne : ¬ Nonempty ((Scheme.Modules.pullback j).obj (𝓛 ⊗ Q) ≅ 𝟙_ Y.Modules) := by
      rintro ⟨e⟩
      obtain ⟨e0⟩ := htriv
      exact hQY ⟨(λ_ _).symm ≪≫ tensorIso e0.symm (Iso.refl _) ≪≫
        (Scheme.Modules.pullbackTensorObjIso j 𝓛 Q).symm ≪≫ e⟩
    have h0 := hzero (𝓛 ⊗ Q) h𝓛Q (fun y => mem_kernelPts_tensor k f L 𝓛 Q hQ _ (hstab y)) hne

    have hχ' : (OModulePresheaf.ofModules f (𝓛 ⊗ Q)).eulerChar 𝒦 = (OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦 := by

      obtain ⟨A₀, i₀, -, d, hi₀, -, -, -, -, hrange₀, hdim₀, -⟩ :=
        RelativeGroupLaw.exists_isClosedImmersion_smoothOfRelativeDimension_range_eq_connectedComponent_of_perfectField
          k (f := f) L
      have := hi₀
      have : ConnectedSpace ↥A := by
        rw [connectedSpace_iff_univ]
        have h := hA.connectedFibres (IsLocalRing.closedPoint k)
        convert h using 1
        exact (Set.eq_univ_of_forall fun y => Subsingleton.elim _ _).symm
      have hsurj : Function.Surjective i₀.base := by
        rw [← Set.range_eq_univ, hrange₀]; exact PreconnectedSpace.connectedComponent_eq_univ _
      have hhomeo : IsHomeomorph i₀.base :=
        isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i₀.isClosedEmbedding.isEmbedding, hsurj⟩
      have hdA : topologicalKrullDim ↥((⊤ : TopologicalSpace.Closeds ↥A) : Set ↥A) ≤ d := by
        refine (topologicalKrullDim_subspace_le ↥A _).trans ?_
        rw [← IsHomeomorph.topologicalKrullDim_eq _ hhomeo, hdim₀]
      have hsupp : (OModulePresheaf.ofModules f 𝓛).SupportedIn ⊤ := by
        intro U hU
        obtain ⟨U, hUa⟩ := U
        have hU' : U = ⊥ := by
          apply le_bot_iff.mp; intro x hx
          have : x ∈ ((U : Set ↥A) ∩ ((⊤ : TopologicalSpace.Closeds ↥A) : Set ↥A)) := ⟨hx, trivial⟩
          rw [hU] at this; exact this.elim
        subst hU'
        have : Subsingleton Γ(A, (⊥ : A.Opens)) := CommRingCat.subsingleton_of_isTerminal A.sheaf.isTerminalOfEmpty
        exact Module.subsingleton Γ(A, (⊥ : A.Opens)) _
      exact OModulePresheaf.eulerChar_ofModules_tensor_eq_of_tensorPow_iso_unit f 𝒦 𝓛
        (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial f 𝓛 h𝓛.exists_trivialization)
        (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial f 𝓛 h𝓛.exists_trivialization)
        ⊤ hsupp d hdA Q hQ.1.exists_trivialization m hm eQ
    exact hχ (hχ'.symm.trans h0)
  · exact hχ (hzero 𝓛 h𝓛 hstab htriv)

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝒦 : A.OrderedAffineCover) (hχ : (OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦 ≠ 0) :
    ∃ (KL : Scheme.{0}) (ι : KL ⟶ A), IsClosedImmersion ι ∧ IsFinite (ι ≫ f) ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
        (∃ κ : T ⟶ KL, κ ≫ ι = x.1) ↔ L.IsInStabilizer 𝓛 t x := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : Flat f := inferInstance
  have : GeometricallyIntegral f := hA.geometricallyIntegral_of_commRing
  have hH0 : ∀ (B : Type) [CommRing B] [Algebra K B],
      Function.Bijective (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K B)))).appTop := by
    intro B _ _
    have hb : Function.Bijective (fun r : B =>
        ((pullback.snd f (Scheme.TwoAffineOpenCover.specMap K B)).appLE ⊤ ⊤ le_top).hom
          ((Scheme.ΓSpecIso (.of B)).inv.hom r)) := hA.bijective_algebraMap_sections_pullback B
    have hι : Function.Bijective (fun r : B => (Scheme.ΓSpecIso (.of B)).inv.hom r) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun s => (Scheme.ΓSpecIso (.of B)).hom.hom s, fun r => ?_, fun s => ?_⟩
      · have h := congrArg (fun φ => φ.hom r) (Scheme.ΓSpecIso (CommRingCat.of B)).inv_hom_id
        simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] using h
      · have h := congrArg (fun φ => φ.hom s) (Scheme.ΓSpecIso (CommRingCat.of B)).hom_inv_id
        simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.coe_comp, Function.comp_apply, RingHom.id_apply] using h
    have happ : Function.Bijective (fun s =>
        ((pullback.snd f (Scheme.TwoAffineOpenCover.specMap K B)).appLE ⊤ ⊤ le_top).hom s) :=
      (Function.Bijective.of_comp_iff _ hι).mp hb
    have heq : (pullback.snd f (Scheme.TwoAffineOpenCover.specMap K B)).appLE ⊤ ⊤ le_top =
        (pullback.snd f (Scheme.TwoAffineOpenCover.specMap K B)).appTop := Scheme.Hom.appLE_eq_app _
    rw [heq] at happ
    exact happ
  obtain ⟨KL, ι, hι, hrep⟩ := RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer L hH0 𝓛 h𝓛
  refine ⟨KL, ι, hι, ?_, fun t x => hrep t x⟩
  have := hι
  have hfin := kernelPts_finite_of_eulerChar_ne_zero K L hA 𝓛 h𝓛 𝒦 hχ
  refine isFinite_of_isProper_of_finite_setOf_comp_eq (𝟙 (Spec (CommRingCat.of K))) (ι ≫ f) (ι ≫ f)
    (Category.comp_id _) fun x => ?_
  refine Set.Finite.of_injOn
    (f := fun y : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (ι ≫ f) =>
      (⟨y.1 ≫ ι, by rw [Category.assoc, y.2]⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f))
    (fun y _ => (hrep (𝟙 _) _).mp ⟨y.1, rfl⟩) (fun y₁ _ y₂ _ h => ?_) hfin
  apply Subtype.ext
  have := congrArg Subtype.val h
  exact (cancel_mono ι).mp this
end S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝒦 : A.OrderedAffineCover) (hχ : (OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦 ≠ 0) :
    ∃ (KL : Scheme.{0}) (ι : KL ⟶ A), IsClosedImmersion ι ∧ IsFinite (ι ≫ f) ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
        (∃ κ : T ⟶ KL, κ ≫ ι = x.1) ↔ L.IsInStabilizer 𝓛 t x := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero.solution
end
