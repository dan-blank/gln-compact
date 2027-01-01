import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateTensorDual
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.CohomologyVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.VanishingUnderIsomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.CechSliceBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.CechProjectiveComplex
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_cechH0_eq_bot_and_subsingleton_HSucc_sliceAt_mumfordBundle_of_not_exists_comp_eq


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hy : ¬ ∃ y₀ : Spec (CommRingCat.of K) ⟶ KM, y₀ ≫ κ = y.1)
    (𝔘 : (pullback f (𝟙 (Spec (CommRingCat.of K)))).OrderedAffineCover) :
    (OModulePresheaf.ofModules (pullback.snd f (𝟙 (Spec (CommRingCat.of K))))
        ((Scheme.Modules.pullback (sliceAt f y)).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).H0 𝔘 = ⊥ ∧
      ∀ i : ℕ, Subsingleton
        ((OModulePresheaf.ofModules (pullback.snd f (𝟙 (Spec (CommRingCat.of K))))
          ((Scheme.Modules.pullback (sliceAt f y)).obj
            (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).HSucc 𝔘 i) := by
  classical
  have : IsProper f := hA.proper

  have trivK : Nonempty ((Scheme.Modules.pullback y.1).obj N ≅
      SheafOfModules.unit (Spec (CommRingCat.of K)).ringCatSheaf) := by
    obtain ⟨U, hU, ⟨eU⟩⟩ := (hN.pullback y.1).exists_trivialization (default : ↥(Spec (CommRingCat.of K)))
    obtain rfl : U = ⊤ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => by rwa [Subsingleton.elim x default]⟩

    refine ⟨((Scheme.Modules.pullbackId _).app _).symm ≪≫
      (Scheme.Modules.pullbackCongr (Scheme.topIso (Spec (CommRingCat.of K))).inv_hom_id.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback (Scheme.topIso (Spec (CommRingCat.of K))).inv).mapIso eU ≪≫
      Scheme.Modules.pullbackUnitIso _⟩
  obtain ⟨eK⟩ := trivK

  have hslice : sliceAt f y ≫ pullback.snd f f = pullback.snd f (𝟙 (Spec (CommRingCat.of K))) ≫ y.1 := pullback.lift_snd _ _ _
  have eN : (Scheme.Modules.pullback (sliceAt f y)).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj N) ≅
      𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of K)))).Modules :=
    (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr hslice).app N ≪≫
      ((Scheme.Modules.pullbackComp _ _).app N).symm ≪≫
      (Scheme.Modules.pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of K))))).mapIso eK ≪≫ Scheme.Modules.pullbackUnitIso _

  obtain ⟨eΛ⟩ := AlgebraicGeometry.Polarisation.nonempty_pullback_sliceAt_mumfordBundle_iso_pullback_fst_translate_tensor_dual K f L M hM y
  have e : (Scheme.Modules.pullback (sliceAt f y)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) ≅
      (Scheme.Modules.pullback (pullback.fst f (𝟙 (Spec (CommRingCat.of K))))).obj ((Scheme.Modules.pullback (L.translate y)).obj M ⊗ Scheme.Modules.dual M) :=
    Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ whiskerRightIso eΛ _ ≪≫ whiskerLeftIso _ eN ≪≫ ρ_ _

  have hP := AlgebraicGeometry.Polarisation.inPicZero_pullback_translate_tensor_dual K f L hc hA M hM y
  have hP1 : ¬ Nonempty (((Scheme.Modules.pullback (L.translate y)).obj M ⊗ Scheme.Modules.dual M) ≅ 𝟙_ A.Modules) := by
    rintro ⟨e1⟩
    apply hy
    apply (hK K (𝟙 (Spec (CommRingCat.of K))) y).mpr
    rw [AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit K f L M hM K (𝟙 (Spec (CommRingCat.of K))) y,
      AlgebraicGeometry.Polarisation.locIsoOnBase_iff_nonempty_iso_of_field]
    exact ⟨eΛ ≪≫ (Scheme.Modules.pullback (pullback.fst f (𝟙 (Spec (CommRingCat.of K))))).mapIso e1 ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _⟩

  have hacy := AlgebraicGeometry.Polarisation.H0_eq_bot_and_subsingleton_HSucc_of_inPicZero_of_not_iso_unit K f L hc hA
    ((Scheme.Modules.pullback (L.translate y)).obj M ⊗ Scheme.Modules.dual M) hP hP1 (𝔘.comap (inv (pullback.fst f (𝟙 (Spec (CommRingCat.of K))))))

  have key := AlgebraicGeometry.OModulePresheaf.H0_eq_bot_and_subsingleton_HSucc_of_iso_pullback_of_isIso f (pullback.fst f (𝟙 (Spec (CommRingCat.of K))))
    ((Scheme.Modules.pullback (L.translate y)).obj M ⊗ Scheme.Modules.dual M) hP.1 _ e (𝔘.comap (inv (pullback.fst f (𝟙 (Spec (CommRingCat.of K)))))) hacy 𝔘
  have hπ : (pullback.fst f (𝟙 (Spec (CommRingCat.of K)))) ≫ f = pullback.snd f (𝟙 (Spec (CommRingCat.of K))) := by
    rw [pullback.condition, Category.comp_id]
  rw [hπ] at key
  exact key
end S_AlgebraicGeometry_Polarisation_cechH0_eq_bot_and_subsingleton_HSucc_sliceAt_mumfordBundle_of_not_exists_comp_eq
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.cechH0_eq_bot_and_subsingleton_HSucc_sliceAt_mumfordBundle_of_not_exists_comp_eq
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hy : ¬ ∃ y₀ : Spec (CommRingCat.of K) ⟶ KM, y₀ ≫ κ = y.1)
    (𝔘 : (pullback f (𝟙 (Spec (CommRingCat.of K)))).OrderedAffineCover) :
    (OModulePresheaf.ofModules (pullback.snd f (𝟙 (Spec (CommRingCat.of K))))
        ((Scheme.Modules.pullback (sliceAt f y)).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).H0 𝔘 = ⊥ ∧
      ∀ i : ℕ, Subsingleton
        ((OModulePresheaf.ofModules (pullback.snd f (𝟙 (Spec (CommRingCat.of K))))
          ((Scheme.Modules.pullback (sliceAt f y)).obj
            (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).HSucc 𝔘 i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_cechH0_eq_bot_and_subsingleton_HSucc_sliceAt_mumfordBundle_of_not_exists_comp_eq.solution
end
namespace FermatProofs.S_Module_forall_eq_zero_and_mem_range_of_forall_baseChange_residueField_of_finite_free


universe u

open TensorProduct

namespace NakayamaAcyclicity

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem lTensor_liftQ_injective
    {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hgf : LinearMap.range f ≤ LinearMap.ker g)
    (hS : ∀ z : ResidueField R ⊗[R] B, g.lTensor (ResidueField R) z = 0 →
      z ∈ LinearMap.range (f.lTensor (ResidueField R))) :
    Function.Injective (((LinearMap.range f).liftQ g hgf).lTensor (ResidueField R)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨z, rfl⟩ :=
    LinearMap.lTensor_surjective (ResidueField R) (Submodule.mkQ_surjective (LinearMap.range f)) w
  have h1 : ((LinearMap.range f).liftQ g hgf).lTensor (ResidueField R)
        (((LinearMap.range f).mkQ).lTensor (ResidueField R) z)
      = g.lTensor (ResidueField R) z := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.liftQ_mkQ]
  rw [h1] at hw
  obtain ⟨y, rfl⟩ := hS z hw
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hq : (LinearMap.range f).mkQ ∘ₗ f = 0 :=
    LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f a)
  rw [hq, LinearMap.lTensor_zero, LinearMap.zero_apply]

theorem free_coker (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (h0 : Function.Injective ((δ 0).lTensor (ResidueField R)))
    (hS : ∀ (i : ℕ) (z : ResidueField R ⊗[R] K (i + 1)),
      (δ (i + 1)).lTensor (ResidueField R) z = 0 →
        z ∈ LinearMap.range ((δ i).lTensor (ResidueField R)))
    (i : ℕ) : Module.Free R (K (i + 1) ⧸ LinearMap.range (δ i)) := by
  induction i with
  | zero =>
    exact Module.free_of_lTensor_residueField_injective (δ 0) (LinearMap.range (δ 0)).mkQ
      (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range _) h0
  | succ i ih =>
    have hle : LinearMap.range (δ i) ≤ LinearMap.ker (δ (i + 1)) :=
      LinearMap.range_le_ker_iff.mpr (hdd i)
    have := ih
    refine Module.free_of_lTensor_residueField_injective
      ((LinearMap.range (δ i)).liftQ (δ (i + 1)) hle) (LinearMap.range (δ (i + 1))).mkQ
      (Submodule.mkQ_surjective _) ?_ (lTensor_liftQ_injective (δ i) (δ (i + 1)) hle (hS i))
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_liftQ]

theorem main (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (h0 : Function.Injective ((δ 0).lTensor (ResidueField R)))
    (hS : ∀ (i : ℕ) (z : ResidueField R ⊗[R] K (i + 1)),
      (δ (i + 1)).lTensor (ResidueField R) z = 0 →
        z ∈ LinearMap.range ((δ i).lTensor (ResidueField R))) :
    (∀ z : K 0, δ 0 z = 0 → z = 0) ∧
      ∀ (i : ℕ) (z : K (i + 1)), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i) := by
  constructor
  · obtain ⟨l', hl'⟩ :=
      (IsLocalRing.split_injective_iff_lTensor_residueField_injective (δ 0)).mpr h0
    intro z hz
    have h := LinearMap.congr_fun hl' z
    rw [LinearMap.comp_apply, hz, map_zero, LinearMap.id_apply] at h
    exact h.symm
  · intro i z hz
    have hle : LinearMap.range (δ i) ≤ LinearMap.ker (δ (i + 1)) :=
      LinearMap.range_le_ker_iff.mpr (hdd i)
    have := free_coker K δ hdd h0 hS i
    obtain ⟨l', hl'⟩ :=
      (IsLocalRing.split_injective_iff_lTensor_residueField_injective
        ((LinearMap.range (δ i)).liftQ (δ (i + 1)) hle)).mpr
        (lTensor_liftQ_injective (δ i) (δ (i + 1)) hle (hS i))
    have hinj : Function.Injective ((LinearMap.range (δ i)).liftQ (δ (i + 1)) hle) :=
      Function.LeftInverse.injective (g := l') fun x => LinearMap.congr_fun hl' x
    have hq : (LinearMap.range (δ i)).mkQ z = 0 := hinj (by
      rw [map_zero, Submodule.mkQ_apply, Submodule.liftQ_apply]; exact hz)
    exact (Submodule.Quotient.mk_eq_zero _).mp hq

end NakayamaAcyclicity

theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (hbdd : ∀ i, n < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (h0 : ∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K 0,
      (δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 → z = 0)
    (hS : ∀ (i : ℕ) (z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K (i + 1)),
      (δ (i + 1)).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
        z ∈ LinearMap.range ((δ i).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) :
    (∀ z : K 0, δ 0 z = 0 → z = 0) ∧
      ∀ (i : ℕ) (z : K (i + 1)), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i) := by
  classical
  have h0' : Function.Injective ((δ 0).lTensor (IsLocalRing.ResidueField R)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact h0 z (by rw [LinearMap.baseChange_eq_ltensor]; exact hz)
  have hS' : ∀ (i : ℕ) (z : IsLocalRing.ResidueField R ⊗[R] K (i + 1)),
      (δ (i + 1)).lTensor (IsLocalRing.ResidueField R) z = 0 →
        z ∈ LinearMap.range ((δ i).lTensor (IsLocalRing.ResidueField R)) := by
    intro i z hz
    obtain ⟨y, hy⟩ := hS i z (by rw [LinearMap.baseChange_eq_ltensor]; exact hz)
    rw [LinearMap.baseChange_eq_ltensor] at hy
    exact ⟨y, hy⟩
  exact NakayamaAcyclicity.main K δ hdd h0' hS'
end S_Module_forall_eq_zero_and_mem_range_of_forall_baseChange_residueField_of_finite_free
end FermatProofs
section


universe u

open TensorProduct

theorem Module.forall_eq_zero_and_mem_range_of_forall_baseChange_residueField_of_finite_free
    (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Free R (K i)]
    (hbdd : ∀ i, n < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (h0 : ∀ z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K 0,
      (δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 → z = 0)
    (hS : ∀ (i : ℕ) (z : (R ⧸ IsLocalRing.maximalIdeal R) ⊗[R] K (i + 1)),
      (δ (i + 1)).baseChange (R ⧸ IsLocalRing.maximalIdeal R) z = 0 →
        z ∈ LinearMap.range ((δ i).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) :
    (∀ z : K 0, δ 0 z = 0 → z = 0) ∧
      ∀ (i : ℕ) (z : K (i + 1)), δ (i + 1) z = 0 → z ∈ LinearMap.range (δ i) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_forall_eq_zero_and_mem_range_of_forall_baseChange_residueField_of_finite_free.solution
end
namespace FermatProofs.S_Module_forall_baseChange_localization_eq_zero_and_mem_range_of_forall_baseChange_field


universe u

open TensorProduct

namespace FibreAcyclic

theorem transfer {X Y : ℕ → Type u} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    (dX : ∀ i, X i →+ X (i + 1)) (dY : ∀ i, Y i →+ Y (i + 1)) (e : ∀ i, X i ≃+ Y i)
    (comm : ∀ i (x : X i), e (i + 1) (dX i x) = dY i (e i x))
    (hY0 : ∀ z : Y 0, dY 0 z = 0 → z = 0)
    (hYS : ∀ (i : ℕ) (z : Y (i + 1)), dY (i + 1) z = 0 → ∃ w : Y i, dY i w = z) :
    (∀ z : X 0, dX 0 z = 0 → z = 0) ∧
      ∀ (i : ℕ) (z : X (i + 1)), dX (i + 1) z = 0 → ∃ w : X i, dX i w = z := by
  refine ⟨fun z hz => ?_, fun i z hz => ?_⟩
  · have h : dY 0 (e 0 z) = 0 := by rw [← comm, hz, map_zero]
    have := hY0 _ h
    exact (e 0).injective (by rw [this, map_zero])
  · have h : dY (i + 1) (e (i + 1) z) = 0 := by rw [← comm, hz, map_zero]
    obtain ⟨w', hw'⟩ := hYS i _ h
    refine ⟨(e i).symm w', (e (i + 1)).injective ?_⟩
    rw [comm, AddEquiv.apply_symm_apply, hw']

variable {S : Type u} [CommRing S]

theorem subsingleton_tensor (A : Type u) [CommRing A] [Algebra S A] (M : Type u) [AddCommGroup M] [Module S M]
    [Subsingleton M] : Subsingleton (A ⊗[S] M) := by
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : A ⊗[S] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hx x, hx y]

end FibreAcyclic

open FibreAcyclic in
theorem solution
    (S : Type u) [CommRing S] (𝔪 : Ideal S) [𝔪.IsMaximal] (n : ℕ)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module S (K i)]
    [∀ i, Module.Finite S (K i)] [∀ i, Module.Projective S (K i)]
    (hbdd : ∀ i, n < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[S] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (B : Type u) [Field B] [Algebra S B] (hB : Function.Surjective (algebraMap S B))
    (h𝔪 : 𝔪 ≤ RingHom.ker (algebraMap S B))
    (h0 : ∀ z : B ⊗[S] K 0, (δ 0).baseChange B z = 0 → z = 0)
    (hS : ∀ (i : ℕ) (z : B ⊗[S] K (i + 1)), (δ (i + 1)).baseChange B z = 0 →
      z ∈ LinearMap.range ((δ i).baseChange B)) :
    (∀ z : Localization.AtPrime 𝔪 ⊗[S] K 0, (δ 0).baseChange (Localization.AtPrime 𝔪) z = 0 → z = 0) ∧
      ∀ (i : ℕ) (z : Localization.AtPrime 𝔪 ⊗[S] K (i + 1)),
        (δ (i + 1)).baseChange (Localization.AtPrime 𝔪) z = 0 →
          z ∈ LinearMap.range ((δ i).baseChange (Localization.AtPrime 𝔪)) := by
  classical
  set R := Localization.AtPrime 𝔪 with hR
  let κ := R ⧸ IsLocalRing.maximalIdeal R

  have : Nontrivial B := inferInstance
  have hkerB : RingHom.ker (algebraMap S B) = 𝔪 :=
    (Ideal.IsMaximal.eq_of_le inferInstance (RingHom.ker_ne_top _) h𝔪).symm
  have hκsurj : Function.Surjective (algebraMap S κ) := Ideal.algebraMap_residueField_surjective 𝔪
  have hkerκ : RingHom.ker (algebraMap S κ) = 𝔪 := by
    refine (Ideal.IsMaximal.eq_of_le inferInstance (RingHom.ker_ne_top _) fun s hs => ?_).symm
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply S R κ, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔪 s).mpr hs
  let qB : (S ⧸ RingHom.ker (algebraMap S B)) ≃ₐ[S] B :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S B) hB
  let qκ : (S ⧸ RingHom.ker (algebraMap S κ)) ≃ₐ[S] κ :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S κ) hκsurj
  let eκB : κ ≃ₗ[S] B :=
    (qκ.symm.trans ((Ideal.quotientEquivAlgOfEq S (hkerκ.trans hkerB.symm)).trans qB)).toLinearEquiv

  have hfinR : ∀ i, Module.Finite R (R ⊗[S] K i) := fun i => inferInstance
  have hfreeR : ∀ i, Module.Free R (R ⊗[S] K i) := fun i => Module.free_of_flat_of_isLocalRing
  have hbddR : ∀ i, n < i → Subsingleton (R ⊗[S] K i) := fun i hi => by
    have := hbdd i hi; exact subsingleton_tensor R (K i)
  have hddR : ∀ i, (δ (i + 1)).baseChange R ∘ₗ (δ i).baseChange R = 0 := fun i => by
    rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]

  let e : ∀ i, κ ⊗[R] (R ⊗[S] K i) ≃+ B ⊗[S] K i := fun i =>
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange S R κ κ (K i)).toAddEquiv).trans
      (TensorProduct.congr eκB (LinearEquiv.refl S (K i))).toAddEquiv
  have comm : ∀ i (x : κ ⊗[R] (R ⊗[S] K i)),
      e (i + 1) ((((δ i).baseChange R).baseChange κ) x) = (δ i).baseChange B (e i x) := by
    intro i x
    induction x using TensorProduct.induction_on with
    | zero => rw [LinearMap.map_zero, AddEquiv.map_zero, AddEquiv.map_zero, LinearMap.map_zero]
    | tmul c y =>
      induction y using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, LinearMap.map_zero, AddEquiv.map_zero, AddEquiv.map_zero, LinearMap.map_zero]
      | tmul r k =>
        simp [e, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      | add a b ha hb =>
        rw [TensorProduct.tmul_add, LinearMap.map_add, AddEquiv.map_add, ha, hb, AddEquiv.map_add,
          LinearMap.map_add]
    | add a b ha hb =>
      rw [LinearMap.map_add, AddEquiv.map_add, ha, hb, AddEquiv.map_add, LinearMap.map_add]
  obtain ⟨h0κ, hSκ⟩ := transfer
    (fun i => (((δ i).baseChange R).baseChange κ).toAddMonoidHom)
    (fun i => ((δ i).baseChange B).toAddMonoidHom) e comm h0
    (fun i z hz => by obtain ⟨w, hw⟩ := hS i z hz; exact ⟨w, hw⟩)

  have hnak := Module.forall_eq_zero_and_mem_range_of_forall_baseChange_residueField_of_finite_free
    R n (fun i => R ⊗[S] K i) hbddR (fun i => (δ i).baseChange R) hddR
    (fun z hz => h0κ z hz)
    (fun i z hz => by obtain ⟨w, hw⟩ := hSκ i z hz; exact ⟨w, hw⟩)
  exact ⟨hnak.1, fun i z hz => hnak.2 i z hz⟩
end S_Module_forall_baseChange_localization_eq_zero_and_mem_range_of_forall_baseChange_field
end FermatProofs
section


universe u

open TensorProduct

theorem Module.forall_baseChange_localization_eq_zero_and_mem_range_of_forall_baseChange_field
    (S : Type u) [CommRing S] (𝔪 : Ideal S) [𝔪.IsMaximal] (n : ℕ)
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module S (K i)]
    [∀ i, Module.Finite S (K i)] [∀ i, Module.Projective S (K i)]
    (hbdd : ∀ i, n < i → Subsingleton (K i))
    (δ : ∀ i, K i →ₗ[S] K (i + 1)) (hdd : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (B : Type u) [Field B] [Algebra S B] (hB : Function.Surjective (algebraMap S B))
    (h𝔪 : 𝔪 ≤ RingHom.ker (algebraMap S B))
    (h0 : ∀ z : B ⊗[S] K 0, (δ 0).baseChange B z = 0 → z = 0)
    (hS : ∀ (i : ℕ) (z : B ⊗[S] K (i + 1)), (δ (i + 1)).baseChange B z = 0 →
      z ∈ LinearMap.range ((δ i).baseChange B)) :
    (∀ z : Localization.AtPrime 𝔪 ⊗[S] K 0, (δ 0).baseChange (Localization.AtPrime 𝔪) z = 0 → z = 0) ∧
      ∀ (i : ℕ) (z : Localization.AtPrime 𝔪 ⊗[S] K (i + 1)),
        (δ (i + 1)).baseChange (Localization.AtPrime 𝔪) z = 0 →
          z ∈ LinearMap.range ((δ i).baseChange (Localization.AtPrime 𝔪)) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_forall_baseChange_localization_eq_zero_and_mem_range_of_forall_baseChange_field.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_localizedModule_cech_comap_of_not_mem_range_of_isAffineOpen


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped TensorProduct

namespace OffKappaAux

theorem appLE_self_apply {X : Scheme} (g : X ⟶ X) (hg : g = 𝟙 X) (U : X.Opens) (e : U ≤ g ⁻¹ᵁ U) (s : Γ(X, U)) :
    (g.appLE U U e) s = s := by
  subst hg
  have h : (homOfLE e).op = 𝟙 (Opposite.op U) := Subsingleton.elim _ _
  have h2 : X.presheaf.map (homOfLE e).op = 𝟙 _ := by rw [h]; exact X.presheaf.map_id _
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  erw [h2]
  rfl

variable {R : Type} [CommRing R] {X : Scheme.{0}} {π : X ⟶ Spec (.of R)}

theorem cocycle_zero_eq_zero (F : OModulePresheaf π) (𝒰 : X.OrderedAffineCover) (h : Subsingleton (F.H0 𝒰))
    (c : F.cochain 𝒰 0) (hc : F.d 𝒰 0 c = 0) : c = 0 := by
  have : (⟨c, hc⟩ : LinearMap.ker (F.d 𝒰 0)) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val this

theorem cocycle_mem_range (F : OModulePresheaf π) (𝒰 : X.OrderedAffineCover) (i : ℕ) (h : Subsingleton (F.HSucc 𝒰 i))
    (c : F.cochain 𝒰 (i + 1)) (hc : F.d 𝒰 (i + 1) c = 0) : c ∈ LinearMap.range (F.d 𝒰 i) := by
  have : (Submodule.Quotient.mk ⟨c, hc⟩ : F.HSucc 𝒰 i) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at this
  exact this

theorem subsingleton_H0 (F : OModulePresheaf π) (𝒰 : X.OrderedAffineCover)
    (h : ∀ c : F.cochain 𝒰 0, F.d 𝒰 0 c = 0 → c = 0) : Subsingleton (F.H0 𝒰) :=
  ⟨fun a b => Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩

theorem subsingleton_HSucc (F : OModulePresheaf π) (𝒰 : X.OrderedAffineCover) (i : ℕ)
    (h : ∀ c : F.cochain 𝒰 (i + 1), F.d 𝒰 (i + 1) c = 0 → c ∈ LinearMap.range (F.d 𝒰 i)) :
    Subsingleton (F.HSucc 𝒰 i) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  exact Submodule.sub_mem _ (h a.1 a.2) (h b.1 b.2)

theorem source_acyclic {B : Type} [CommRing B] (P C : ℕ → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module B (P i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module B (C i)]
    (dP : ∀ i, P i →ₗ[B] P (i + 1)) (dC : ∀ i, C i →ₗ[B] C (i + 1)) (Θ : ∀ i, P i →ₗ[B] C i)
    (hΘd : ∀ i, Θ (i + 1) ∘ₗ dP i = dC i ∘ₗ Θ i)
    (c1 : ∀ x, dP 0 x = 0 → Θ 0 x = 0 → x = 0)
    (c3 : ∀ (i : ℕ) x, dP (i + 1) x = 0 → Θ (i + 1) x ∈ LinearMap.range (dC i) → x ∈ LinearMap.range (dP i))
    (hC0 : ∀ c, dC 0 c = 0 → c = 0) (hCS : ∀ (i : ℕ) c, dC (i + 1) c = 0 → c ∈ LinearMap.range (dC i)) :
    (∀ z, dP 0 z = 0 → z = 0) ∧ ∀ (i : ℕ) z, dP (i + 1) z = 0 → z ∈ LinearMap.range (dP i) := by
  refine ⟨fun z hz => c1 z hz (hC0 _ ?_), fun i z hz => c3 i z hz (hCS _ _ ?_)⟩
  · calc _ = Θ (0 + 1) (dP 0 z) := (LinearMap.congr_fun (hΘd 0) z).symm
      _ = 0 := (congrArg (Θ (0 + 1)) hz).trans (LinearMap.map_zero _)
  · calc _ = Θ (i + 1 + 1) (dP (i + 1) z) := (LinearMap.congr_fun (hΘd (i + 1)) z).symm
      _ = 0 := (congrArg (Θ (i + 1 + 1)) hz).trans (LinearMap.map_zero _)

theorem target_acyclic {B : Type} [CommRing B] (P C : ℕ → Type) [∀ i, AddCommGroup (P i)] [∀ i, Module B (P i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module B (C i)]
    (dP : ∀ i, P i →ₗ[B] P (i + 1)) (dC : ∀ i, C i →ₗ[B] C (i + 1)) (Θ : ∀ i, P i →ₗ[B] C i)
    (hΘd : ∀ i, Θ (i + 1) ∘ₗ dP i = dC i ∘ₗ Θ i)
    (c2 : ∀ y, dC 0 y = 0 → ∃ x, dP 0 x = 0 ∧ Θ 0 x = y)
    (c4 : ∀ (i : ℕ) y, dC (i + 1) y = 0 → ∃ x, dP (i + 1) x = 0 ∧ Θ (i + 1) x - y ∈ LinearMap.range (dC i))
    (hP0 : ∀ x, dP 0 x = 0 → x = 0) (hPS : ∀ (i : ℕ) x, dP (i + 1) x = 0 → x ∈ LinearMap.range (dP i)) :
    (∀ c, dC 0 c = 0 → c = 0) ∧ ∀ (i : ℕ) c, dC (i + 1) c = 0 → c ∈ LinearMap.range (dC i) := by
  refine ⟨fun c hc => ?_, fun i c hc => ?_⟩
  · obtain ⟨x, hx1, hx2⟩ := c2 c hc
    rw [← hx2, hP0 x hx1, LinearMap.map_zero]
  · obtain ⟨x, hx1, hx2⟩ := c4 i c hc
    obtain ⟨w, hw⟩ := hPS i x hx1
    have h1 : Θ (i + 1) x ∈ LinearMap.range (dC i) :=
      ⟨Θ i w, (LinearMap.congr_fun (hΘd i) w).symm.trans (congrArg (Θ (i + 1)) hw)⟩
    exact (Submodule.sub_mem_iff_right _ h1).mp hx2

end OffKappaAux

theorem OffKappaGeo.isNoetherianRing_sections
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

theorem OffKappaGeo.isInvertible_mumfordBundle_tensor
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N) :
    Scheme.Modules.IsInvertible (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) := by
  refine Scheme.Modules.IsInvertible.tensor_monoidalV2 ?_ (hN.pullback _)
  unfold mumfordBundle
  exact (hM.pullback _).tensor_monoidalV2 ((hM.dual_monoidalV2.1.pullback _).tensor_monoidalV2 (hM.dual_monoidalV2.1.pullback _))

open OffKappaAux in

theorem OffKappaGeo.kpoint
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (V : A.Opens) (hV : IsAffineOpen V) (𝔪 : MaximalSpectrum Γ(A, V)) :
    ∃ (y : {p : Spec (CommRingCat.of K) ⟶ A // p ≫ f = 𝟙 _}) (ψ : Γ(A, V) →+* K),
      y.1.base (IsLocalRing.closedPoint K) = hV.fromSpec.base 𝔪.toPrimeSpectrum ∧
      Function.Surjective ψ ∧ 𝔪.asIdeal ≤ RingHom.ker ψ ∧
      y.1 = Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec := by
  classical
  have : JacobsonSpace A := LocallyOfFiniteType.jacobsonSpace f
  have hyp522 : IsClosed ({hV.fromSpec.base 𝔪.toPrimeSpectrum} : Set A) := by
    have h1 : 𝔪.toPrimeSpectrum ∈ closedPoints (Spec Γ(A, V)) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔪.toPrimeSpectrum).mpr 𝔪.isMaximal
    rw [← hV.fromSpec.isOpenEmbedding.preimage_closedPoints] at h1
    exact h1
  obtain ⟨y, hy0⟩ : ∃ y : {p : Spec (CommRingCat.of K) ⟶ A // p ≫ f = 𝟙 _},
      y.1.base (IsLocalRing.closedPoint K) = hV.fromSpec.base 𝔪.toPrimeSpectrum := by
    refine ⟨(pointEquivClosedPoint f).symm ⟨_, hyp522⟩, ?_⟩
    have := congrArg Subtype.val ((pointEquivClosedPoint f).apply_symm_apply ⟨_, hyp522⟩)
    exact this
  have hyV : y.1.base (IsLocalRing.closedPoint K) ∈ (V : Set A) := by
    rw [hy0, ← hV.range_fromSpec]; exact ⟨_, rfl⟩
  have hle : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ y.1 ⁻¹ᵁ V := by
    intro p _
    show y.1.base p ∈ (V : Set A)
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K)]
    exact hyV
  let ψ : Γ(A, V) →+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.comp (y.1.appLE V ⊤ hle).hom
  have hx : y.1 = Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec y.1 hV (isAffineOpen_top _) hle
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
    have h2 : CommRingCat.ofHom ψ = y.1.appLE V ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom := rfl
    rw [h2, Spec.map_comp, Category.assoc, h1, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  refine ⟨y, ψ, hy0, ?_, ?_, hx⟩
  · intro c
    refine ⟨(f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c), ?_⟩
    change (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom ((y.1.appLE V ⊤ hle).hom
      ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) = c
    have h3 : (y.1.appLE V ⊤ hle).hom ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) =
        ((f.appLE ⊤ V le_top ≫ y.1.appLE V ⊤ hle)).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c) := rfl
    rw [h3, Scheme.Hom.appLE_comp_appLE]
    rw [appLE_self_apply (y.1 ≫ f) y.2]
    exact congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id
  · have hpt : (Spec.map (CommRingCat.ofHom ψ)).base (IsLocalRing.closedPoint K) = 𝔪.toPrimeSpectrum := by
      apply hV.fromSpec.isOpenEmbedding.injective
      rw [← hy0, hx]
      rfl
    intro s hs
    have hcomap : PrimeSpectrum.comap ψ (IsLocalRing.closedPoint K) = 𝔪.toPrimeSpectrum := by
      rw [← hpt]; rfl
    have : s ∈ (PrimeSpectrum.comap ψ (IsLocalRing.closedPoint K)).asIdeal := by
      rw [hcomap]; exact hs
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at this
    rw [RingHom.mem_ker]
    by_contra hne
    exact (IsLocalRing.mem_maximalIdeal _).mp this (isUnit_iff_ne_zero.mpr hne)

open OffKappaAux in

theorem OffKappaGeo.baseChange_mumfordBundle_tensor_acyclic
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V) [IsSeparated f]
    (hF : Scheme.Modules.IsInvertible (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))
    (y : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) (hy : ¬ ∃ y₀ : Spec (CommRingCat.of K) ⟶ KM, y₀ ≫ κ = y.1)
    (ψ : Γ(A, V) →+* K) (hx : y.1 = Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec) :
    letI _ : Algebra Γ(A, V) K := ψ.toAlgebra
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI π : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules :=
      (Scheme.Modules.pullback (sliceAt f xV)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GK := OModulePresheaf.ofModules (pullback.snd π (Scheme.TwoAffineOpenCover.specMap Γ(A, V) K))
      ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap Γ(A, V) K))).obj MV)
    (∀ c, GK.d (𝒰.baseChange π K) 0 c = 0 → c = 0) ∧
      ∀ (i : ℕ) c, GK.d (𝒰.baseChange π K) (i + 1) c = 0 → c ∈ LinearMap.range (GK.d (𝒰.baseChange π K) i) := by
  classical
  let algψ : Algebra Γ(A, V) K := ψ.toAlgebra
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f)) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffineHom (pullback.fst f (𝟙 (Spec (CommRingCat.of K)))) := MorphismProperty.pullback_fst _ _ inferInstance
  have hx' : y.1 = Scheme.TwoAffineOpenCover.specMap Γ(A, V) K ≫ hV.fromSpec := hx
  have hL1 := @AlgebraicGeometry.Polarisation.nonempty_cechEquiv_sliceAt_comap_baseChange_of_isAffineOpen
    K _ A f inferInstance (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV
    K _ algψ (𝟙 (Spec (CommRingCat.of K))) y hx'
  have hL1a := hL1.1
  have eSK := hL1.2
  obtain ⟨e0K⟩ := hL1a
  have hSA := AlgebraicGeometry.Polarisation.cechH0_eq_bot_and_subsingleton_HSucc_sliceAt_mumfordBundle_of_not_exists_comp_eq
    K f L hc hA M hM κ hκ hfin hK N hN y hy (𝒦.comap (pullback.fst f (𝟙 (Spec (CommRingCat.of K)))))
  have hyp170 := hSA.1
  have hHSsub := hSA.2
  refine ⟨fun c hc => cocycle_zero_eq_zero _ _ ?_ c hc, fun i c hc => cocycle_mem_range _ _ i ?_ c hc⟩
  · have : Subsingleton ((OModulePresheaf.ofModules (pullback.snd f (𝟙 (Spec (CommRingCat.of K))))
        ((Scheme.Modules.pullback (sliceAt f y)).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))).H0
          (𝒦.comap (pullback.fst f (𝟙 (Spec (CommRingCat.of K)))))) := by
      rw [hyp170]; infer_instance
    exact e0K.symm.toEquiv.subsingleton
  · have eSKi := eSK i
    obtain ⟨ei⟩ := eSKi
    have := hHSsub i
    exact ei.symm.toEquiv.subsingleton

open OffKappaAux in

theorem OffKappaGeo.subsingleton_localizedModule_of_acyclic
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [IsSeparated f]
    (F : (pullback f f).Modules) (hF : Scheme.Modules.IsInvertible F)
    (𝒦 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V) (𝔪 : MaximalSpectrum Γ(A, V)) :
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI π : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules := (Scheme.Modules.pullback (sliceAt f xV)).obj F
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GV := OModulePresheaf.ofModules π MV
    letI GR := OModulePresheaf.ofModules (pullback.snd π (Scheme.TwoAffineOpenCover.specMap Γ(A, V) (Localization.AtPrime 𝔪.asIdeal)))
      ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap Γ(A, V) (Localization.AtPrime 𝔪.asIdeal)))).obj MV)
    (∀ c, GR.d (𝒰.baseChange π (Localization.AtPrime 𝔪.asIdeal)) 0 c = 0 → c = 0) →
    (∀ (i : ℕ) c, GR.d (𝒰.baseChange π (Localization.AtPrime 𝔪.asIdeal)) (i + 1) c = 0 →
        c ∈ LinearMap.range (GR.d (𝒰.baseChange π (Localization.AtPrime 𝔪.asIdeal)) i)) →
    Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (GV.H0 𝒰)) ∧
      ∀ i : ℕ, Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (GV.HSucc 𝒰 i)) := by
  intro h0 hS
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f)) := MorphismProperty.pullback_fst _ _ inferInstance
  have htrivV := (hF.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).exists_trivialization
  have hR0 := subsingleton_H0 _ _ h0
  have hEE := @AlgebraicGeometry.OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial
    Γ(A, V) _ _ (pullback.snd f (hV.fromSpec ≫ f)) inferInstance (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f)))
    ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).obj F)
    htrivV (Localization.AtPrime 𝔪.asIdeal) _ _
  have hflat := hEE.2 (IsLocalization.flat (Localization.AtPrime 𝔪.asIdeal) 𝔪.asIdeal.primeCompl)
  have hflat1 := hflat.1
  obtain ⟨b0⟩ := hflat1
  have bS := hflat.2
  refine ⟨?_, fun i => ?_⟩
  · have := hR0
    have := b0.symm.toEquiv.subsingleton
    exact (IsLocalizedModule.isBaseChange 𝔪.asIdeal.primeCompl (Localization.AtPrime 𝔪.asIdeal)
      (LocalizedModule.mkLinearMap 𝔪.asIdeal.primeCompl _)).equiv.symm.toEquiv.subsingleton
  · have hRSi := subsingleton_HSucc _ _ i (hS i)
    have bSi := bS i
    obtain ⟨bi⟩ := bSi
    have := hRSi
    have := bi.symm.toEquiv.subsingleton
    exact (IsLocalizedModule.isBaseChange 𝔪.asIdeal.primeCompl (Localization.AtPrime 𝔪.asIdeal)
      (LocalizedModule.mkLinearMap 𝔪.asIdeal.primeCompl _)).equiv.symm.toEquiv.subsingleton

open OffKappaAux in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V) :
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI π : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules :=
      (Scheme.Modules.pullback (sliceAt f xV)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GV := OModulePresheaf.ofModules π MV
    ∀ 𝔪 : MaximalSpectrum Γ(A, V), hV.fromSpec.base 𝔪.toPrimeSpectrum ∉ Set.range κ.base →
      Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (GV.H0 𝒰)) ∧
        ∀ i : ℕ, Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (GV.HSucc 𝒰 i)) := by
  classical
  intro 𝔪 h𝔪
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : IsAffineHom (pullback.fst f (hV.fromSpec ≫ f)) := MorphismProperty.pullback_fst _ _ inferInstance
  have h𝔪max : 𝔪.asIdeal.IsMaximal := 𝔪.isMaximal

  have hF := OffKappaGeo.isInvertible_mumfordBundle_tensor K f L M hM N hN
  have htrivV := (hF.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).exists_trivialization
  have : IsNoetherianRing Γ(A, V) := OffKappaGeo.isNoetherianRing_sections K f V hV

  have hkp := OffKappaGeo.kpoint K f V hV 𝔪
  obtain ⟨y, hkp1⟩ := hkp
  obtain ⟨ψ, hkp2⟩ := hkp1
  have hy0 := hkp2.1
  have hsurj := hkp2.2.1
  have hker := hkp2.2.2.1
  have hx := hkp2.2.2.2
  have hy : ¬ ∃ y₀ : Spec (CommRingCat.of K) ⟶ KM, y₀ ≫ κ = y.1 := by
    rintro ⟨y₀, hy₀⟩
    apply h𝔪
    refine ⟨y₀.base (IsLocalRing.closedPoint K), ?_⟩
    rw [← hy0, ← hy₀]
    rfl
  let algψ : Algebra Γ(A, V) K := ψ.toAlgebra

  have hδ := OffKappaGeo.baseChange_mumfordBundle_tensor_acyclic K f L hc hA M hM κ hκ hfin hK N hN 𝒦 V hV hF y hy ψ hx

  have hGex := @AlgebraicGeometry.OModulePresheaf.exists_projective_complex_forall_baseChange_quasiIso_cech_of_locallyTrivial
      Γ(A, V) _ _ _ (pullback.snd f (hV.fromSpec ≫ f)) inferInstance inferInstance
      ((Scheme.Modules.pullback (sliceAt f (⟨hV.fromSpec, rfl⟩ : SchemeHomOver (hV.fromSpec ≫ f) f))).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))
      htrivV (𝒦.comap (pullback.fst f (hV.fromSpec ≫ f))) (Fintype.card 𝒦.ι) (by
        change Fintype.card 𝒦.ι ≤ Fintype.card 𝒦.ι + 1; omega)
  obtain ⟨Kc, _i1, _i2, _i3, _i4, δ, hdd, hbdd, φ, hφ, Θ, hG⟩ := hGex

  have hGK := hG K
  have hsrc := source_acyclic _ _ (fun i => (δ i).baseChange K) _ (Θ K) hGK.1 hGK.2.2.1 hGK.2.2.2.2.1 hδ.1 hδ.2

  have hAfib := Module.forall_baseChange_localization_eq_zero_and_mem_range_of_forall_baseChange_field
    Γ(A, V) 𝔪.asIdeal (Fintype.card 𝒦.ι) Kc hbdd δ hdd K hsurj hker hsrc.1 hsrc.2
  have hGR := hG (Localization.AtPrime 𝔪.asIdeal)
  have htgt := target_acyclic _ _ (fun i => (δ i).baseChange (Localization.AtPrime 𝔪.asIdeal)) _
    (Θ (Localization.AtPrime 𝔪.asIdeal)) hGR.1 hGR.2.2.2.1 hGR.2.2.2.2.2 hAfib.1 hAfib.2

  exact OffKappaGeo.subsingleton_localizedModule_of_acyclic K f
    (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N) hF 𝒦 V hV 𝔪 htgt.1 htgt.2
end S_AlgebraicGeometry_Polarisation_subsingleton_localizedModule_cech_comap_of_not_mem_range_of_isAffineOpen
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.subsingleton_localizedModule_cech_comap_of_not_mem_range_of_isAffineOpen
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (V : A.Opens) (hV : IsAffineOpen V) :
    letI tV : Spec (CommRingCat.of Γ(A, V)) ⟶ Spec (CommRingCat.of K) := hV.fromSpec ≫ f
    letI xV : SchemeHomOver tV f := ⟨hV.fromSpec, rfl⟩
    letI π : pullback f tV ⟶ Spec (CommRingCat.of Γ(A, V)) := pullback.snd f tV
    letI MV : (pullback f tV).Modules :=
      (Scheme.Modules.pullback (sliceAt f xV)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tV) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒰 : (pullback f tV).OrderedAffineCover := 𝒦.comap (pullback.fst f tV)
    letI GV := OModulePresheaf.ofModules π MV
    ∀ 𝔪 : MaximalSpectrum Γ(A, V), hV.fromSpec.base 𝔪.toPrimeSpectrum ∉ Set.range κ.base →
      Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (GV.H0 𝒰)) ∧
        ∀ i : ℕ, Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl (GV.HSucc 𝒰 i)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_localizedModule_cech_comap_of_not_mem_range_of_isAffineOpen.solution
end
