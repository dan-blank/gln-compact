import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Modules.FinrankSumLocalLengths
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.LocalizedCechVanishing
namespace FermatProofs.S_Module_exists_pow_maximalIdeal_smul_top_baseChange_eq_bot_of_isFiniteLength_of_isPrime


universe u v w

open TensorProduct

theorem solution
    (S : Type u) [CommRing S] (H : Type v) [AddCommGroup H] [Module S H] (hH : IsFiniteLength S H)
    (𝔭 : Ideal S) [𝔭.IsPrime]
    (B : Type w) [CommRing B] [Algebra S B] [IsLocalization.AtPrime B 𝔭] [IsLocalRing B] :
    ∃ n : ℕ, IsLocalRing.maximalIdeal B ^ n • (⊤ : Submodule B (B ⊗[S] H)) = ⊥ := by
  classical
  obtain ⟨hNoeth, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hH

  obtain ⟨N0, hnormalCoreMem, hyp219⟩ := IsArtinian.set_has_minimal (R := S) (M := H)
    (Set.range fun n : ℕ => (𝔭 ^ n • ⊤ : Submodule S H)) ⟨_, 0, rfl⟩
  obtain ⟨n, rfl⟩ := hnormalCoreMem
  have hle : (𝔭 ^ (n + 1) • ⊤ : Submodule S H) ≤ 𝔭 ^ n • ⊤ :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))
  have hstab : (𝔭 ^ (n + 1) • ⊤ : Submodule S H) = 𝔭 ^ n • ⊤ := by
    by_contra hne
    exact hyp219 _ ⟨n + 1, rfl⟩ (lt_of_le_of_ne hle hne)

  set N : Submodule S H := 𝔭 ^ n • ⊤ with hN
  have hNle : N ≤ 𝔭 • N := by
    rw [hN, ← Submodule.mul_smul, ← pow_succ', hstab]
  have hNfg : N.FG := (isNoetherian_def.mp hNoeth) N
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔭 N hNfg hNle
  have hrp : r ∉ 𝔭 := by
    intro h
    have : (1 : S) ∈ 𝔭 := by
      have := 𝔭.sub_mem h hr1
      rwa [sub_sub_cancel] at this
    exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one 𝔭).mpr this)
  have hunit : IsUnit (algebraMap S B r) := IsLocalization.map_units B (⟨r, hrp⟩ : 𝔭.primeCompl)
  obtain ⟨u, hu⟩ := hunit
  refine ⟨n, ?_⟩

  have key : ∀ a : S, a ∈ 𝔭 ^ n → ∀ t : B ⊗[S] H, algebraMap S B a • t = 0 := by
    intro a ha t
    induction t using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    | tmul b h =>
      have hah : r • (a • h) = 0 := hr _ (Submodule.smul_mem_smul ha Submodule.mem_top)
      have hb : r • (b * ↑u⁻¹) = b := by
        rw [Algebra.smul_def, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one]
      calc algebraMap S B a • (b ⊗ₜ[S] h) = (algebraMap S B a * b) ⊗ₜ[S] h := by
            rw [TensorProduct.smul_tmul', smul_eq_mul]
        _ = (a • b) ⊗ₜ[S] h := by rw [Algebra.smul_def]
        _ = b ⊗ₜ[S] (a • h) := TensorProduct.smul_tmul a b h
        _ = (r • (b * ↑u⁻¹)) ⊗ₜ[S] (a • h) := by rw [hb]
        _ = (b * ↑u⁻¹) ⊗ₜ[S] (r • (a • h)) := TensorProduct.smul_tmul r _ _
        _ = 0 := by rw [hah, TensorProduct.tmul_zero]
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 B, ← Ideal.map_pow, eq_bot_iff]
  refine Submodule.smul_le.mpr fun x hx t _ => ?_
  rw [Submodule.mem_bot]
  simp only [Ideal.map, Ideal.span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx' => obtain ⟨a, ha, rfl⟩ := hx'; exact key a ha t
  | zero => exact zero_smul _ _
  | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_eq_mul, mul_smul, hx, smul_zero]
end S_Module_exists_pow_maximalIdeal_smul_top_baseChange_eq_bot_of_isFiniteLength_of_isPrime
end FermatProofs
section


universe u v w

open TensorProduct

theorem Module.exists_pow_maximalIdeal_smul_top_baseChange_eq_bot_of_isFiniteLength_of_isPrime
    (S : Type u) [CommRing S] (H : Type v) [AddCommGroup H] [Module S H] (hH : IsFiniteLength S H)
    (𝔭 : Ideal S) [𝔭.IsPrime]
    (B : Type w) [CommRing B] [Algebra S B] [IsLocalization.AtPrime B 𝔭] [IsLocalRing B] :
    ∃ n : ℕ, IsLocalRing.maximalIdeal B ^ n • (⊤ : Submodule B (B ⊗[S] H)) = ⊥ := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_pow_maximalIdeal_smul_top_baseChange_eq_bot_of_isFiniteLength_of_isPrime.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_pow_maximalIdeal_smul_cech_sliceAt_stalk_eq_bot


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace StalkTorsionAux

theorem smul_top_eq_bot_of_linearEquiv {R : Type} [CommRing R] {M M' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (I : Ideal R) (e : M ≃ₗ[R] M') (h : I • (⊤ : Submodule R M') = ⊥) :
    I • (⊤ : Submodule R M) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  intro a ha m _
  rw [Submodule.mem_bot]
  apply e.injective
  rw [map_smul, map_zero]
  have : a • e m ∈ I • (⊤ : Submodule R M') := Submodule.smul_mem_smul ha Submodule.mem_top
  rwa [h, Submodule.mem_bot] at this

theorem smul_top_eq_bot_of_subsingleton {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    [Subsingleton M] (I : Ideal R) : I • (⊤ : Submodule R M) = ⊥ := by
  rw [show (⊤ : Submodule R M) = ⊥ from Subsingleton.elim _ _, Submodule.smul_bot]

theorem pow_smul_top_eq_bot_mono {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (I : Ideal R) {m n : ℕ} (hmn : m ≤ n) (h : I ^ m • (⊤ : Submodule R M) = ⊥) :
    I ^ n • (⊤ : Submodule R M) = ⊥ :=
  le_bot_iff.mp ((Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)).trans h.le)

theorem subsingleton_HSucc_of_card_lt {R : Type} [CommRing R] {X : Scheme.{0}} {π : X ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (𝒰 : X.OrderedAffineCover) (i : ℕ) (h : Fintype.card 𝒰.ι < i + 2) :
    Subsingleton (F.HSucc 𝒰 i) := by
  have : IsEmpty (𝒰.Idx (i + 1)) := ⟨fun s => by
    have := Fintype.card_le_of_injective s.1 s.2.injective
    simp only [Fintype.card_fin] at this
    omega⟩
  have : Subsingleton (F.cochain 𝒰 (i + 1)) := inferInstance
  have : Subsingleton (LinearMap.ker (F.d 𝒰 (i + 1))) := inferInstance
  infer_instance

end StalkTorsionAux

theorem isNoetherianRing_sections_of_isAffineOpen
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (V : A.Opens) (hV : IsAffineOpen V) : IsNoetherianRing Γ(A, V) := by
  let algK : Algebra K Γ(A, V) := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
  have hFT : Algebra.FiniteType K Γ(A, V) := by
    have h1 : RingHom.FiniteType (f.appLE ⊤ V le_top).hom :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
    have hbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv
    have h2 : ((f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).FiniteType :=
      h1.comp (RingHom.FiniteType.of_surjective _ hbij.surjective)
    exact h2
  exact Algebra.FiniteType.isNoetherianRing K Γ(A, V)

theorem torsion_of_offKappa
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (V : A.Opens) (hV : IsAffineOpen V) (hyV : y ∈ V)
    (H : Type) [AddCommGroup H] [Module Γ(A, V) H] [Module.Finite Γ(A, V) H]
    (hH : ∀ 𝔪 : MaximalSpectrum Γ(A, V), hV.fromSpec.base 𝔪.toPrimeSpectrum ∉ Set.range κ.base →
      Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl H)) :
    letI algR : Algebra Γ(A, V) (A.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
    ∃ n : ℕ, IsLocalRing.maximalIdeal (A.presheaf.stalk y) ^ n •
      (⊤ : Submodule (A.presheaf.stalk y) (TensorProduct Γ(A, V) (A.presheaf.stalk y) H)) = ⊥ := by
  classical
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  let algR : Algebra Γ(A, V) (A.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
  have hloc : IsLocalization.AtPrime (A.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hyV⟩

  let algK : Algebra K Γ(A, V) := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ V le_top).hom.toAlgebra
  have hFT : Algebra.FiniteType K Γ(A, V) := by
    have h1 : RingHom.FiniteType (f.appLE ⊤ V le_top).hom :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
    have hbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom :=
      ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv
    have h2 : ((f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).FiniteType :=
      h1.comp (RingHom.FiniteType.of_surjective _ hbij.surjective)
    exact h2
  let : Module K H := Module.compHom H (algebraMap K Γ(A, V))
  have : IsScalarTower K Γ(A, V) H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

  have : IsClosedImmersion κ := hκ
  have : IsFinite (κ ≫ f) := hfin
  have hKMfin : Set.Finite (Set.univ : Set KM) := by
    have := (κ ≫ f).finite_preimage_singleton (IsLocalRing.closedPoint K)
    refine this.subset fun z _ => ?_
    show (κ ≫ f).base z ∈ ({IsLocalRing.closedPoint K} : Set _)
    exact Subsingleton.elim _ _
  have : Finite KM := Set.finite_univ_iff.mp hKMfin
  have hTfin : Set.Finite {𝔪 : MaximalSpectrum Γ(A, V) | hV.fromSpec.base 𝔪.toPrimeSpectrum ∈ Set.range κ.base} := by
    refine Set.Finite.preimage (f := fun 𝔪 : MaximalSpectrum Γ(A, V) => hV.fromSpec.base 𝔪.toPrimeSpectrum) ?_ (Set.finite_range κ.base)
    intro a _ b _ hab
    exact MaximalSpectrum.toPrimeSpectrum_injective (hV.fromSpec.isOpenEmbedding.injective hab)
  have hT : ∀ 𝔪 : MaximalSpectrum Γ(A, V), 𝔪 ∉ hTfin.toFinset → Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl H) := by
    intro 𝔪 h𝔪
    refine hH 𝔪 ?_
    simpa using h𝔪
  have hfl := (Module.finite_and_finrank_eq_sum_length_localizedModule_of_forall_subsingleton K Γ(A, V) H hTfin.toFinset hT).2.1
  exact Module.exists_pow_maximalIdeal_smul_top_baseChange_eq_bot_of_isFiniteLength_of_isPrime Γ(A, V) H hfl
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal (A.presheaf.stalk y)

theorem partT
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (V : A.Opens) (hV : IsAffineOpen V) (hyV : y ∈ V) :
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI πV : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules :=
      (Scheme.Modules.pullback (sliceAt f xV)).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GV := OModulePresheaf.ofModules πV MV
    letI algR : Algebra Γ(A, V) (A.presheaf.stalk y) :=
      TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
    (∃ n : ℕ, IsLocalRing.maximalIdeal (A.presheaf.stalk y) ^ n •
      (⊤ : Submodule (A.presheaf.stalk y) (TensorProduct Γ(A, V) (A.presheaf.stalk y) (GV.H0 𝒰))) = ⊥) ∧
    ∀ i : ℕ, ∃ n : ℕ, IsLocalRing.maximalIdeal (A.presheaf.stalk y) ^ n •
      (⊤ : Submodule (A.presheaf.stalk y) (TensorProduct Γ(A, V) (A.presheaf.stalk y) (GV.HSucc 𝒰 i))) = ⊥ := by
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : IsNoetherianRing Γ(A, V) := isNoetherianRing_sections_of_isAffineOpen K f V hV
  have hF : Scheme.Modules.IsInvertible (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) := by
    refine Scheme.Modules.IsInvertible.tensor_monoidalV2 ?_ (hN.pullback _)
    unfold mumfordBundle
    exact (hM.pullback _).tensor_monoidalV2 ((hM.dual_monoidalV2.1.pullback _).tensor_monoidalV2 (hM.dual_monoidalV2.1.pullback _))
  have htrivV := (hF.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)) f))).exists_trivialization
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))) := MorphismProperty.pullback_fst _ _ inferInstance
  have hCF := AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial (pullback.snd f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))) ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)) f))).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)) htrivV (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))))
  have hL2 := AlgebraicGeometry.Polarisation.subsingleton_localizedModule_cech_comap_of_not_mem_range_of_isAffineOpen
    K f L hc hA M hM κ hκ hfin hK N hN 𝒦 V hV
  have hCF0 := hCF.1
  have hCFS := hCF.2
  refine ⟨?_, fun i => ?_⟩
  · have := hCF0
    exact torsion_of_offKappa K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y V hV hyV _ (fun 𝔪 h𝔪 => (hL2 𝔪 h𝔪).1)
  · have := hCFS i
    exact torsion_of_offKappa K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y V hV hyV _ (fun 𝔪 h𝔪 => (hL2 𝔪 h𝔪).2 i)

theorem partA0
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (V : A.Opens) (hV : IsAffineOpen V) (hyV : y ∈ V) :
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
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI πV : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules :=
      (Scheme.Modules.pullback (sliceAt f xV)).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GV := OModulePresheaf.ofModules πV MV
    letI algR : Algebra Γ(A, V) R := TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
    Nonempty (G.H0 𝒦R ≃ₗ[R] TensorProduct Γ(A, V) R (GV.H0 𝒰)) := by
  have : IsProper f := hA.proper
  let algR : Algebra Γ(A, V) (A.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
  have hloc : IsLocalization.AtPrime (A.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  have hflat : Module.Flat Γ(A, V) (A.presheaf.stalk y) :=
    IsLocalization.flat (A.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
  have hx : A.fromSpecStalk y = (Scheme.TwoAffineOpenCover.specMap Γ(A, V) (A.presheaf.stalk y)) ≫ hV.fromSpec := by
    rw [← hV.fromSpecStalk_eq_fromSpecStalk hyV]
    rfl
  have hF : Scheme.Modules.IsInvertible (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) := by
    refine Scheme.Modules.IsInvertible.tensor_monoidalV2 ?_ (hN.pullback _)
    unfold mumfordBundle
    exact (hM.pullback _).tensor_monoidalV2 ((hM.dual_monoidalV2.1.pullback _).tensor_monoidalV2 (hM.dual_monoidalV2.1.pullback _))
  have htrivV := (hF.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)) f))).exists_trivialization
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))) := MorphismProperty.pullback_fst _ _ inferInstance
  have hL1 := @AlgebraicGeometry.Polarisation.nonempty_cechEquiv_sliceAt_comap_baseChange_of_isAffineOpen
    K _ A f inferInstance (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV
    (A.presheaf.stalk y) _ algR (A.fromSpecStalk y ≫ f) ⟨A.fromSpecStalk y, rfl⟩ hx
  have hEE := (@AlgebraicGeometry.OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial
    Γ(A, V) _ _ (pullback.snd f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))) inferInstance (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)))) ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)) f))).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)) htrivV (A.presheaf.stalk y) _ algR).2 hflat
  have hL1a := hL1.1
  obtain ⟨e0⟩ := hL1a
  have hEEa := hEE.1
  obtain ⟨b0⟩ := hEEa
  exact ⟨e0.trans b0⟩

theorem stalk_cohomology_annihilated_affine_open
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (V : A.Opens) (hV : IsAffineOpen V) (hyV : y ∈ V) :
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
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI πV : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules :=
      (Scheme.Modules.pullback (sliceAt f xV)).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GV := OModulePresheaf.ofModules πV MV
    letI algR : Algebra Γ(A, V) R := TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
    ∀ i : ℕ, Nonempty (G.HSucc 𝒦R i ≃ₗ[R] TensorProduct Γ(A, V) R (GV.HSucc 𝒰 i)) := by
  have : IsProper f := hA.proper
  let algR : Algebra Γ(A, V) (A.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
  have hloc : IsLocalization.AtPrime (A.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨y, hyV⟩
  have hflat : Module.Flat Γ(A, V) (A.presheaf.stalk y) :=
    IsLocalization.flat (A.presheaf.stalk y) (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
  have hx : A.fromSpecStalk y = (Scheme.TwoAffineOpenCover.specMap Γ(A, V) (A.presheaf.stalk y)) ≫ hV.fromSpec := by
    rw [← hV.fromSpecStalk_eq_fromSpecStalk hyV]
    rfl
  have hF : Scheme.Modules.IsInvertible (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) := by
    refine Scheme.Modules.IsInvertible.tensor_monoidalV2 ?_ (hN.pullback _)
    unfold mumfordBundle
    exact (hM.pullback _).tensor_monoidalV2 ((hM.dual_monoidalV2.1.pullback _).tensor_monoidalV2 (hM.dual_monoidalV2.1.pullback _))
  have htrivV := (hF.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)) f))).exists_trivialization
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))) := MorphismProperty.pullback_fst _ _ inferInstance
  have hL1 := @AlgebraicGeometry.Polarisation.nonempty_cechEquiv_sliceAt_comap_baseChange_of_isAffineOpen
    K _ A f inferInstance (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV
    (A.presheaf.stalk y) _ algR (A.fromSpecStalk y ≫ f) ⟨A.fromSpecStalk y, rfl⟩ hx
  have hEE := (@AlgebraicGeometry.OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial
    Γ(A, V) _ _ (pullback.snd f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K))) inferInstance (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)))) ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K)) f))).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)) htrivV (A.presheaf.stalk y) _ algR).2 hflat
  intro i
  have hL1b := hL1.2
  have hL1c := hL1b i
  obtain ⟨ei⟩ := hL1c
  have hEEb := hEE.2
  have hbi := hEEb i
  obtain ⟨bi⟩ := hbi
  exact ⟨ei.trans bi⟩

open StalkTorsionAux in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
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
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R (G.H0 𝒦R)) = ⊥ ∧
      ∀ i : ℕ, IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R (G.HSucc 𝒦R i)) = ⊥ := by
  classical
  have hV0 := exists_isAffineOpen_mem_and_subset (X := A) (x := y) (U := ⊤) trivial
  rcases hV0 with ⟨V, hV, hyV, hsub⟩
  let algR : Algebra Γ(A, V) (A.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk A.presheaf (⟨y, hyV⟩ : (V : A.Opens))
  have hT := partT K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y V hV hyV
  have hT0 := hT.1
  have hTS := hT.2
  have hA0 := partA0 K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y V hV hyV
  have hAS := stalk_cohomology_annihilated_affine_open K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y V hV hyV
  obtain ⟨e0⟩ := hA0
  obtain ⟨n0, hn0⟩ := hT0
  have key0 := smul_top_eq_bot_of_linearEquiv _ e0 hn0
  choose nS hnS using hTS
  refine ⟨n0 + ∑ i ∈ Finset.range (Fintype.card 𝒦.ι), nS i, ?_, fun i => ?_⟩
  · exact pow_smul_top_eq_bot_mono _ (Nat.le_add_right _ _) key0
  · by_cases hi : i < Fintype.card 𝒦.ι
    · have hle : nS i ≤ n0 + ∑ j ∈ Finset.range (Fintype.card 𝒦.ι), nS j :=
        le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (nS j)) (Finset.mem_range.mpr hi))
      have hASi := hAS i
      obtain ⟨ei⟩ := hASi
      exact pow_smul_top_eq_bot_mono _ hle (smul_top_eq_bot_of_linearEquiv _ ei (hnS i))
    · exact @smul_top_eq_bot_of_subsingleton _ _ _ _ _
        (subsingleton_HSucc_of_card_lt _ _ i (by show Fintype.card 𝒦.ι < i + 2; omega)) _
end S_AlgebraicGeometry_Polarisation_exists_pow_maximalIdeal_smul_cech_sliceAt_stalk_eq_bot
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_pow_maximalIdeal_smul_cech_sliceAt_stalk_eq_bot
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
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
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R (G.H0 𝒦R)) = ⊥ ∧
      ∀ i : ℕ, IsLocalRing.maximalIdeal R ^ n • (⊤ : Submodule R (G.HSucc 𝒦R i)) = ⊥ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_pow_maximalIdeal_smul_cech_sliceAt_stalk_eq_bot.solution
end
