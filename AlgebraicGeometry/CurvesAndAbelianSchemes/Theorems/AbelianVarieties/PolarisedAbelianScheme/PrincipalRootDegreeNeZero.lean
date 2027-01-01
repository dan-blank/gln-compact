import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.KernelOfSymmetrisedPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianDualNumberTorsionPoint
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.LocallyIsomorphicOnBase
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_natCast_add_ne_zero_of_principalRoot_of_rootedSymmetricOfType_of_isAlgClosed


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
p2m_open_scoped "BigOperators CategoryTheory.MonoidalCategory TensorProduct"

namespace MUnit

theorem exists_ringHom_comp_eq {S S' K : Type} [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
    [Algebra.FiniteType S S'] [Field K] [IsAlgClosed K] (φ : S →+* K) :
    ∃ σ : S' →+* K, σ.comp (algebraMap S S') = φ := by
  classical
  let : Algebra S K := φ.toAlgebra
  have : Nontrivial (K ⊗[S] S') := inferInstance
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (K ⊗[S] S')
  let : Field ((K ⊗[S] S') ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite K ((K ⊗[S] S') ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing K _
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := (K ⊗[S] S') ⧸ 𝔪)
  let e : K ≃+* ((K ⊗[S] S') ⧸ 𝔪) := RingEquiv.ofBijective (algebraMap K ((K ⊗[S] S') ⧸ 𝔪)) hbij
  refine ⟨(e.symm : ((K ⊗[S] S') ⧸ 𝔪) →+* K).comp ((Ideal.Quotient.mk 𝔪).comp
    (Algebra.TensorProduct.includeRight : S' →ₐ[S] K ⊗[S] S').toRingHom), ?_⟩
  ext s
  have h1 : (Algebra.TensorProduct.includeRight : S' →ₐ[S] K ⊗[S] S') (algebraMap S S' s) = algebraMap K (K ⊗[S] S') (φ s) := by
    change (1 : K) ⊗ₜ[S] (algebraMap S S' s) = algebraMap K (K ⊗[S] S') (algebraMap S K s)
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  change e.symm (Ideal.Quotient.mk 𝔪 ((Algebra.TensorProduct.includeRight : S' →ₐ[S] K ⊗[S] S') (algebraMap S S' s))) = φ s
  rw [h1, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact e.symm_apply_apply (φ s)

theorem memKernel_congr {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) {R : Type} [CommRing R] {t₁ t₂ : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
    (p : Spec (CommRingCat.of R) ⟶ A) (h₁ : p ≫ f = t₁) (h₂ : p ≫ f = t₂) :
    Polarisation.MemKernel f L 𝓛 t₁ ⟨p, h₁⟩ ↔ Polarisation.MemKernel f L 𝓛 t₂ ⟨p, h₂⟩ := by
  subst h; rfl

theorem memKernel_iff_of_locIsoOnBase {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) {𝓛 𝓜 : A.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (h : LocIsoOnBase f 𝓛 𝓜) {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (y : SchemeHomOver t f) : MemKernel f L 𝓛 t y ↔ MemKernel f L 𝓜 t y := by
  have hΛ := LocIsoOnBase.mumfordBundle_of_isInvertible f L h𝓛 h𝓜 h
  have comm : sliceAt f y ≫ (pullback.fst f f ≫ f) = pullback.snd f t ≫ t := by
    rw [← Category.assoc, sliceAt, pullback.lift_fst, pullback.condition]
  have hs := LocIsoOnBase.pullback_of_comp_eq (pullback.snd f t) (sliceAt f y) t comm hΛ
  have E := LocIsoOnBase.equivalence (pullback.snd f t)
  constructor
  · intro hk; exact E.trans (E.symm hs) hk
  · intro hk; exact E.trans hs hk

theorem isInvertible_tensorPower {X : Scheme.{0}} (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (n : ℕ) :
    Scheme.Modules.IsInvertible (Scheme.Modules.moduleTensorPower M n) := by
  induction n with
  | zero => exact Scheme.Modules.isInvertible_unit X
  | succ n ih => exact ih.tensor_monoidalV2 hM

theorem epi_spec_away {R : Type} [CommRing R] (s : R) (hs : IsUnit s) :
    Epi (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))) := by
  have hbij : Function.Bijective (algebraMap R (Localization.Away s)) := by
    have e := IsLocalization.atUnits R (Submonoid.powers s) (S := Localization.Away s)
      (by rintro z ⟨k, rfl⟩; exact hs.pow k)
    have : (algebraMap R (Localization.Away s) : R → _) = e := by
      ext z; exact (e.commutes z).symm
    rw [this]; exact e.bijective
  have : IsIso (CommRingCat.ofHom (algebraMap R (Localization.Away s))) :=
    (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  infer_instance

theorem exists_isUnit_of_span_eq_top {R : Type} [CommRing R] [IsLocalRing R] {m : ℕ} (r : Fin m → R)
    (hr : Ideal.span (Set.range r) = ⊤) : ∃ j, IsUnit (r j) := by
  by_contra hne
  have hle : Ideal.span (Set.range r) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).2 (fun hu' => hne ⟨j, hu'⟩)
  rw [hr, top_le_iff] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle

theorem main
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))

    (L' : RelativeGroupLaw K (pullback.snd u.f t))
    (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd u.f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst u.f t =
        (u.L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1)
    (𝓛₀ : (pullback u.f t).Modules) (a b : ℕ) (hab : 1 ≤ a + b) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hker : Polarisation.KernelTrivial (pullback.snd u.f t) L' 𝓛₀)
    (hroot : Polarisation.LocIsoOnBase (pullback.snd u.f t)
      ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol)
      (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f t) L')).obj 𝓛₀) b))
    (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) (hg : 0 < g) :
    ((a + b : ℕ) : K) ≠ 0 := by
  classical

  obtain ⟨φ₀, rfl⟩ : ∃ φ₀ : S →+* K, Spec.map (CommRingCat.ofHom φ₀) = t :=
    ⟨(Spec.preimage t).hom, by rw [CommRingCat.ofHom_hom]; exact Spec.map_preimage t⟩
  intro hzero

  have hX := IsPullback.of_hasPullback u.f (Spec.map (CommRingCat.ofHom φ₀))
  have hA' : AbelianSchemePropertyBundle K (pullback.snd u.f (Spec.map (CommRingCat.ofHom φ₀))) := u.bundle.of_isPullback hX
  have hc' : L'.IsCommutative := hA'.isCommutative L'
  have := u.bundle.smooth
  have hdim' := AlgebraicGeometry.topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected φ₀ u.f u.bundle.connectedFibres g u.dim_fibre

  obtain ⟨y, hyn, hyred, hyne⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_nsmul_eq_one_dualNumber_ne_one_of_natCast_eq_zero L' hc' hA' g hdim' hg (a + b) (by exact_mod_cast hzero)
  apply hyne

  have hmemT := (AlgebraicGeometry.Polarisation.memKernel_symmetrisedPower_iff_memKernel_nsmul_add (pullback.snd u.f (Spec.map (CommRingCat.ofHom φ₀))) L' hc' hA' 𝓛₀ h𝓛₀ a b hab
      (DualNumber K) (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) y).2
      (by rw [hyn]; exact AlgebraicGeometry.Polarisation.locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit_of_commRing _ L' 𝓛₀ h𝓛₀ _ _)

  have hinvT : Scheme.Modules.IsInvertible (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗
      Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f (Spec.map (CommRingCat.ofHom φ₀))) L')).obj 𝓛₀) b) :=
    (isInvertible_tensorPower _ h𝓛₀ a).tensor_monoidalV2 (isInvertible_tensorPower _ (h𝓛₀.pullback _) b)
  have hmemP := (memKernel_iff_of_locIsoOnBase (pullback.snd u.f (Spec.map (CommRingCat.ofHom φ₀))) L'
      (u.pol_isInvertible.pullback _) hinvT hroot _ y).2 hmemT

  have hmemA := (AlgebraicGeometry.Polarisation.memKernel_iff_memKernel_comp_of_isPullback φ₀ hX u.L L' (fun t' P Q => hL' _ t' P Q) u.pol u.pol_isInvertible _ (Iso.refl _)
      (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) y).1 hmemP

  obtain ⟨S', _, _, _, _, x', -, -, hmem⟩ := hu.2.1
  have : Algebra.FiniteType S S' := inferInstance
  obtain ⟨σ, hσ⟩ := exists_ringHom_comp_eq (S := S) (S' := S') (K := K) φ₀
  let instKε : Algebra S' (DualNumber K) := ((algebraMap K (DualNumber K)).comp σ).toAlgebra
  have hbase : Spec.map (CommRingCat.ofHom ((algebraMap S' (DualNumber K)).comp (algebraMap S S'))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ Spec.map (CommRingCat.ofHom φ₀) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    change ((algebraMap K (DualNumber K)).comp σ).comp (algebraMap S S') = (algebraMap K (DualNumber K)).comp φ₀
    rw [RingHom.comp_assoc, hσ]
  have hyS : (y.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom φ₀))) ≫ u.f =
      Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ Spec.map (CommRingCat.ofHom φ₀) := by
    rw [Category.assoc, hX.w, ← Category.assoc, y.2]
  obtain ⟨m, r, hr, hloc⟩ := (hmem (DualNumber K) ⟨y.1 ≫ pullback.fst u.f _, by rw [hbase]; exact hyS⟩).1
    ((memKernel_congr u.f u.L u.pol hbase _ (by rw [hbase]; exact hyS) hyS).2 hmemA)

  obtain ⟨j, hj⟩ := exists_isUnit_of_span_eq_top r hr
  obtain ⟨h, hh⟩ := hloc j
  have hepi := epi_spec_away (r j) hj

  have hyfst : y.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom φ₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ (Spec.map (CommRingCat.ofHom σ) ≫ (x' h).1) := by
    conv at hh => rhs; rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have h3 : y.1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom φ₀)) =
        Spec.map (CommRingCat.ofHom (algebraMap S' (DualNumber K))) ≫ (x' h).1 := hepi.left_cancellation _ _ hh
    rw [h3, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

  have hρ : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (algebraMap K (DualNumber K)) = RingHom.id K := by
      ext z; simp
    rw [this, CommRingCat.ofHom_id, Spec.map_id]
  have hz : Spec.map (CommRingCat.ofHom σ) ≫ (x' h).1 =
      (L'.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ pullback.fst u.f (Spec.map (CommRingCat.ofHom φ₀)) := by
    have := congrArg (fun q => Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫ q) hyfst
    simp only [← Category.assoc] at this
    rw [hρ, Category.id_comp, hyred] at this
    exact this.symm

  apply Subtype.ext
  apply pullback.hom_ext
  · rw [hyfst, hz, ← Category.assoc]
    have h1 := L'.one_natural (𝟙 (Spec (CommRingCat.of K))) (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) (Category.comp_id _)
    have h1' : Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) ≫ (L'.one (𝟙 (Spec (CommRingCat.of K)))).1 =
        (L'.one (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))).1 := congrArg Subtype.val h1
    rw [h1']
  · rw [y.2, (L'.one _).2]

end MUnit

theorem solution
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))

    (L' : RelativeGroupLaw K (pullback.snd u.f t))
    (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd u.f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst u.f t =
        (u.L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1)
    (𝓛₀ : (pullback u.f t).Modules) (a b : ℕ) (hab : 1 ≤ a + b) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hker : Polarisation.KernelTrivial (pullback.snd u.f t) L' 𝓛₀)
    (hroot : Polarisation.LocIsoOnBase (pullback.snd u.f t)
      ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol)
      (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f t) L')).obj 𝓛₀) b))
    (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) (hg : 0 < g) :
    ((a + b : ℕ) : K) ≠ 0 :=
  MUnit.main δ hδd hd u t L' hL' 𝓛₀ a b hab h𝓛₀ hker hroot hu hg
end S_AlgebraicGeometry_PolarisedAbelianScheme_natCast_add_ne_zero_of_principalRoot_of_rootedSymmetricOfType_of_isAlgClosed
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators MonoidalCategory

theorem AlgebraicGeometry.PolarisedAbelianScheme.natCast_add_ne_zero_of_principalRoot_of_rootedSymmetricOfType_of_isAlgClosed
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S)
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S))

    (L' : RelativeGroupLaw K (pullback.snd u.f t))
    (hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of K)) (P Q : SchemeHomOver t' (pullback.snd u.f t)),
      (L'.mul t' P Q).1 ≫ pullback.fst u.f t =
        (u.L.mul (t' ≫ t)
          ⟨P.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst u.f t, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1)
    (𝓛₀ : (pullback u.f t).Modules) (a b : ℕ) (hab : 1 ≤ a + b) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hker : Polarisation.KernelTrivial (pullback.snd u.f t) L' 𝓛₀)
    (hroot : Polarisation.LocIsoOnBase (pullback.snd u.f t)
      ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol)
      (Scheme.Modules.moduleTensorPower 𝓛₀ a ⊗ Scheme.Modules.moduleTensorPower ((Scheme.Modules.pullback (Polarisation.negMor (pullback.snd u.f t) L')).obj 𝓛₀) b))
    (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) (hg : 0 < g) :
    ((a + b : ℕ) : K) ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_natCast_add_ne_zero_of_principalRoot_of_rootedSymmetricOfType_of_isAlgClosed.solution
end
