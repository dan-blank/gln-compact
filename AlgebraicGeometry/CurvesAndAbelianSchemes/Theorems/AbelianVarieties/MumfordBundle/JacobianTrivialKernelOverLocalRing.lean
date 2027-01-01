import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTrivialKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianTrivialKernelOfEulerCharacteristic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianTrivialKernelOfGeometricFibres
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullbackToField
namespace FermatProofs.S_Module_finrank_add_alternatingSum_finrank_eq_of_finite_complex


universe u

namespace FinrankComplexW4

theorem telescope (n : ℕ) (κ r d h : ℕ → ℤ) (h0 : ℤ)
    (hd : ∀ i, d i = κ i + r i) (hh : ∀ i, h i = κ (i + 1) - r i) (hh0 : h0 = κ 0)
    (hrn : r n = 0) :
    h0 + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * h i =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * d i := by
  rw [Finset.sum_range_succ']
  have key : ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ (i + 1) * r (i + 1) + (-1 : ℤ) ^ (i + 1) * r i) =
      (-1) ^ n * r n - (-1) ^ 0 * r 0 := by
    rw [← Finset.sum_range_sub (fun i => (-1 : ℤ) ^ i * r i) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e1 : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * h i =
      ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ (i + 1) * κ (i + 1) - (-1 : ℤ) ^ (i + 1) * r i) :=
    Finset.sum_congr rfl fun i _ => by rw [hh]; ring
  have e2 : ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * d (i + 1) =
      ∑ i ∈ Finset.range n, ((-1 : ℤ) ^ (i + 1) * κ (i + 1) + (-1 : ℤ) ^ (i + 1) * r (i + 1)) :=
    Finset.sum_congr rfl fun i _ => by rw [hd]; ring
  rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, hh0, hd 0]
  rw [Finset.sum_add_distrib, hrn] at key
  linear_combination (-1 : ℤ) * key

end FinrankComplexW4

open FinrankComplexW4 in
theorem solution
    (k : Type u) [Field k]
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module k (K i)] [∀ i, Module.Finite k (K i)]
    (δ : ∀ i, K i →ₗ[k] K (i + 1)) (hδδ : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (K i))
    (H0 : Type u) [AddCommGroup H0] [Module k H0] (e₀ : H0 ≃ₗ[k] LinearMap.ker (δ 0))
    (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (π : ∀ i, LinearMap.ker (δ (i + 1)) →ₗ[k] H i) (hπ : ∀ i, Function.Surjective (π i))
    (hπker : ∀ i, LinearMap.ker (π i) =
      (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) :
    (Module.finrank k H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * (Module.finrank k (H i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (K i) : ℤ) := by
  have hle : ∀ i, LinearMap.range (δ i) ≤ LinearMap.ker (δ (i + 1)) := by
    intro i x hx
    obtain ⟨y, rfl⟩ := hx
    rw [LinearMap.mem_ker]
    have h := congrArg (fun f => f y) (hδδ i)
    simpa using h
  have hd : ∀ i, (Module.finrank k (K i) : ℤ) =
      (Module.finrank k (LinearMap.ker (δ i)) : ℤ) + (Module.finrank k (LinearMap.range (δ i)) : ℤ) := by
    intro i
    have h := LinearMap.finrank_range_add_finrank_ker (δ i)
    omega
  have hh : ∀ i, (Module.finrank k (H i) : ℤ) =
      (Module.finrank k (LinearMap.ker (δ (i + 1))) : ℤ) - (Module.finrank k (LinearMap.range (δ i)) : ℤ) := by
    intro i
    have h1 := LinearMap.finrank_range_add_finrank_ker (π i)
    rw [LinearMap.range_eq_top.mpr (hπ i), finrank_top, hπker i,
      (Submodule.comapSubtypeEquivOfLe (hle i)).finrank_eq] at h1
    omega
  have hh0 : (Module.finrank k H0 : ℤ) = (Module.finrank k (LinearMap.ker (δ 0)) : ℤ) := by
    rw [e₀.finrank_eq]
  have hrn : (Module.finrank k (LinearMap.range (δ n)) : ℤ) = 0 := by
    have := hbdd (n + 1) (Nat.lt_succ_self n)
    have hδn : δ n = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
    rw [hδn, LinearMap.range_zero, finrank_bot]
    rfl
  exact telescope n (fun i => (Module.finrank k (LinearMap.ker (δ i)) : ℤ))
    (fun i => (Module.finrank k (LinearMap.range (δ i)) : ℤ))
    (fun i => (Module.finrank k (K i) : ℤ)) (fun i => (Module.finrank k (H i) : ℤ))
    (Module.finrank k H0 : ℤ) hd hh hh0 hrn
end S_Module_finrank_add_alternatingSum_finrank_eq_of_finite_complex
end FermatProofs
section


universe u

theorem Module.finrank_add_alternatingSum_finrank_eq_of_finite_complex
    (k : Type u) [Field k]
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module k (K i)] [∀ i, Module.Finite k (K i)]
    (δ : ∀ i, K i →ₗ[k] K (i + 1)) (hδδ : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (K i))
    (H0 : Type u) [AddCommGroup H0] [Module k H0] (e₀ : H0 ≃ₗ[k] LinearMap.ker (δ 0))
    (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (π : ∀ i, LinearMap.ker (δ (i + 1)) →ₗ[k] H i) (hπ : ∀ i, Function.Surjective (π i))
    (hπker : ∀ i, LinearMap.ker (π i) =
      (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) :
    (Module.finrank k H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * (Module.finrank k (H i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (K i) : ℤ) := by p2m_exact_reverting @_root_.FermatProofs.S_Module_finrank_add_alternatingSum_finrank_eq_of_finite_complex.solution
end
namespace FermatProofs.S_Module_exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing


universe u

open TensorProduct

namespace AlgChiModel

theorem subsingleton_tensor (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Subsingleton M] : Subsingleton (A ⊗[R] M) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : A ⊗[R] M, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h x, h y]

theorem apply_eq_of_sub_mem {A M N : Type u} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {p q : Submodule A M} (π : p →ₗ[A] N) (hπker : LinearMap.ker π = q.comap p.subtype)
    (a b : p) (h : (a : M) - (b : M) ∈ q) : π a = π b := by
  rw [← LinearMap.sub_mem_ker_iff, hπker, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
  exact h

end AlgChiModel

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype)) :
    ∃ χ₀ : ℤ, ∀ (A : Type u) [Field A] [Algebra R A]
      (H0 : Type u) [AddCommGroup H0] [Module A H0] (_e₀ : H0 ≃ₗ[A] LinearMap.ker ((d 0).baseChange A))
      (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
      (φ : ∀ i, LinearMap.ker ((d (i + 1)).baseChange A) →ₗ[A] H i)
      (_hφ : ∀ i, Function.Surjective (φ i))
      (_hφker : ∀ i, LinearMap.ker (φ i) =
        (LinearMap.range ((d i).baseChange A)).comap (LinearMap.ker ((d (i + 1)).baseChange A)).subtype),
      (Module.finrank A H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * (Module.finrank A (H i) : ℤ) = χ₀ := by
  obtain ⟨K, iK1, iK2, iK3, iK4, δ, hδδ, hKbdd, ψ, hψ, h0inj, h0surj, hinj, hsurj⟩ :=
    Module.exists_projective_complex_quasiIso_of_flat_complex R C d hdd n hbdd hfin0 hfin
  refine ⟨∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank R (K i) : ℤ), ?_⟩
  intro A _ _ H0 _ _ e₀ H _ _ π hπ hπker
  have : ∀ i, Module.Flat R (K i) := fun i => inferInstance
  obtain ⟨obj48, obj50, binj, bsurj⟩ := Module.quasiIso_baseChange_of_quasiIso_of_flat R K δ hδδ C d hdd n
    hKbdd hbdd ψ hψ h0inj h0surj hinj hsurj A

  have hmapsto : ∀ (i : ℕ) (x : LinearMap.ker ((δ i).baseChange A)),
      (ψ i).baseChange A (x : A ⊗[R] K i) ∈ LinearMap.ker ((d i).baseChange A) := by
    intro i x
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hψ, LinearMap.baseChange_comp,
      LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ∀ i, LinearMap.ker ((δ i).baseChange A) →ₗ[A] LinearMap.ker ((d i).baseChange A),
      ∀ (i : ℕ) (x : LinearMap.ker ((δ i).baseChange A)),
        ((ρ i x : LinearMap.ker ((d i).baseChange A)) : A ⊗[R] C i) = (ψ i).baseChange A (x : A ⊗[R] K i) :=
    ⟨fun i => LinearMap.codRestrict _ ((ψ i).baseChange A ∘ₗ (LinearMap.ker ((δ i).baseChange A)).subtype)
      (hmapsto i), fun _ _ => rfl⟩

  have hρ0 : Function.Bijective (ρ 0) := by
    constructor
    · intro x y hxy
      have hval := congrArg Subtype.val hxy
      rw [hρ, hρ] at hval
      have h := obj48 ((x : A ⊗[R] K 0) - (y : A ⊗[R] K 0))
        (by rw [map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_zero])
        (by rw [map_sub, hval, sub_self])
      exact Subtype.ext (sub_eq_zero.mp h)
    · intro y
      obtain ⟨x, hx, hxy⟩ := obj50 (y : A ⊗[R] C 0) (LinearMap.mem_ker.mp y.2)
      exact ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, Subtype.ext (by rw [hρ]; exact hxy)⟩
  let e₀' : H0 ≃ₗ[A] LinearMap.ker ((δ 0).baseChange A) :=
    e₀.trans (LinearEquiv.ofBijective (ρ 0) hρ0).symm

  obtain ⟨π', hπ'def⟩ : ∃ π' : ∀ i, LinearMap.ker ((δ (i + 1)).baseChange A) →ₗ[A] H i,
      ∀ (i : ℕ) (x : LinearMap.ker ((δ (i + 1)).baseChange A)), π' i x = π i (ρ (i + 1) x) :=
    ⟨fun i => π i ∘ₗ ρ (i + 1), fun _ _ => rfl⟩
  have hπ' : ∀ i, Function.Surjective (π' i) := by
    intro i h
    obtain ⟨y, rfl⟩ := hπ i h
    obtain ⟨x, hx, hxy⟩ := bsurj i (y : A ⊗[R] C (i + 1)) (LinearMap.mem_ker.mp y.2)
    refine ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, ?_⟩
    rw [hπ'def]
    exact AlgChiModel.apply_eq_of_sub_mem (π i) (hπker i) _ y (by rw [hρ]; exact hxy)
  have hπ'ker : ∀ i, LinearMap.ker (π' i) =
      (LinearMap.range ((δ i).baseChange A)).comap (LinearMap.ker ((δ (i + 1)).baseChange A)).subtype := by
    intro i
    ext x
    rw [LinearMap.mem_ker, hπ'def, ← LinearMap.mem_ker, hπker,
      Submodule.mem_comap, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_subtype, hρ]
    constructor
    · exact binj i (x : A ⊗[R] K (i + 1)) (LinearMap.mem_ker.mp x.2)
    · rintro ⟨z, hz⟩
      refine ⟨(ψ i).baseChange A z, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hψ i, LinearMap.baseChange_comp,
        LinearMap.comp_apply, hz]

  have : ∀ i, Module.Finite A (A ⊗[R] K i) := fun i => inferInstance
  have hKbddA : ∀ i, n < i → Subsingleton (A ⊗[R] K i) := fun i hi => by
    have := hKbdd i hi
    exact AlgChiModel.subsingleton_tensor R A (K i)
  have hδδA : ∀ i, (δ (i + 1)).baseChange A ∘ₗ (δ i).baseChange A = 0 := fun i => by
    rw [← LinearMap.baseChange_comp, hδδ, LinearMap.baseChange_zero]
  rw [Module.finrank_add_alternatingSum_finrank_eq_of_finite_complex A (fun i => A ⊗[R] K i)
    (fun i => (δ i).baseChange A) hδδA n hKbddA H0 e₀' H π' hπ' hπ'ker]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Module.Free R (K i) := Module.free_of_flat_of_isLocalRing
  rw [Module.finrank_baseChange]
end S_Module_exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing
end FermatProofs
section


universe u

open TensorProduct

theorem Module.exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype)) :
    ∃ χ₀ : ℤ, ∀ (A : Type u) [Field A] [Algebra R A]
      (H0 : Type u) [AddCommGroup H0] [Module A H0] (_e₀ : H0 ≃ₗ[A] LinearMap.ker ((d 0).baseChange A))
      (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
      (φ : ∀ i, LinearMap.ker ((d (i + 1)).baseChange A) →ₗ[A] H i)
      (_hφ : ∀ i, Function.Surjective (φ i))
      (_hφker : ∀ i, LinearMap.ker (φ i) =
        (LinearMap.range ((d i).baseChange A)).comap (LinearMap.ker ((d (i + 1)).baseChange A)).subtype),
      (Module.finrank A H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * (Module.finrank A (H i) : ℤ) = χ₀ := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing.solution
end
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace MumfordModelChi

theorem isEmpty_idx {V : Scheme.{u}} (K : V.OrderedAffineCover) {i : ℕ} (hi : Fintype.card K.ι < i + 1) :
    IsEmpty (K.Idx i) := by
  refine ⟨fun s => ?_⟩
  have hinj : Function.Injective s.1 := s.2.injective
  have := Fintype.card_le_of_injective s.1 hinj
  simp only [Fintype.card_fin] at this
  omega

theorem subsingleton_cochain {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) {i : ℕ} (hi : Fintype.card K.ι < i + 1) :
    Subsingleton (F.cochain K i) := by
  have := isEmpty_idx K hi
  infer_instance

end MumfordModelChi

open MumfordModelChi in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    [IsProper π] [Flat π] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (𝒰 : X.OrderedAffineCover) :
    ∃ χ₀ : ℤ, ∀ (A : Type u) [Field A] [Algebra R A],
      (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).eulerChar (𝒰.baseChange π A)
        = χ₀ := by

  rcases Nat.eq_zero_or_pos (Fintype.card 𝒰.ι) with h0 | hpos
  ·
    refine ⟨0, fun A _ _ => ?_⟩
    rw [OModulePresheaf.eulerChar_def]
    have : Fintype.card (𝒰.baseChange π A).ι = 0 := h0
    rw [this, Finset.range_zero, Finset.sum_empty]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card 𝒰.ι = m + 1 := ⟨Fintype.card 𝒰.ι - 1, by omega⟩
  have hflat : ∀ i, Module.Flat R ((OModulePresheaf.ofModules π M).cochain 𝒰 i) := fun i =>
    OModulePresheaf.flat_cochain_ofModules_of_locallyTrivial π M htriv 𝒰 i
  have hfinC : (OModulePresheaf.ofModules π M).CechFinite 𝒰 := OModulePresheaf.cechFinite_ofModules_of_locallyTrivial π M htriv 𝒰
  obtain ⟨χ₀, hχ⟩ :=
    Module.exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing R
      (fun i => (OModulePresheaf.ofModules π M).cochain 𝒰 i) (fun i => (OModulePresheaf.ofModules π M).d 𝒰 i) (fun i => (OModulePresheaf.ofModules π M).d_comp_d 𝒰 i) m
      (fun i hi => subsingleton_cochain (OModulePresheaf.ofModules π M) 𝒰 (by omega)) hfinC.1 hfinC.2
  refine ⟨χ₀, fun A _ _ => ?_⟩

  obtain ⟨⟨⟨e₀⟩, hS⟩, -⟩ := OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial π 𝒰 M htriv A
  choose φ hφ using hS
  have key := hχ A
    ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
      ((Scheme.Modules.pullback (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).H0
      (𝒰.baseChange π A))
    e₀
    (fun i => (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
      ((Scheme.Modules.pullback (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).HSucc
      (𝒰.baseChange π A) i)
    φ (fun i => (hφ i).1) (fun i => (hφ i).2)
  rw [OModulePresheaf.eulerChar_def, show Fintype.card (𝒰.baseChange π A).ι = m + 1 from hm, Finset.sum_range_succ']
  rw [← key]
  simp only [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_succ, pow_zero, one_mul]
  ring
end S_AlgebraicGeometry_OModulePresheaf_exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.OModulePresheaf.exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R))
    [IsProper π] [Flat π] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (𝒰 : X.OrderedAffineCover) :
    ∃ χ₀ : ℤ, ∀ (A : Type u) [Field A] [Algebra R A],
      (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).eulerChar (𝒰.baseChange π A)
        = χ₀ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (K : Type) [Field K] [Algebra R K]
    (hK : KernelTrivial (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj 𝓛)) :
    KernelTrivial f L 𝓛 := by
  classical
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : CompactSpace A := by
    have := QuasiCompact.isCompact_preimage (f := f) (Set.univ) isOpen_univ isCompact_univ
    simpa using (isCompact_univ_iff).mp (by simpa using this)
  obtain ⟨𝒰⟩ := AlgebraicGeometry.Scheme.nonempty_orderedAffineCover_of_compactSpace A
  have htriv := h𝓛.exists_trivialization

  obtain ⟨χ₀, hχ⟩ := @AlgebraicGeometry.OModulePresheaf.exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing
    R _ _ _ A f inferInstance inferInstance 𝓛 htriv 𝒰

  have hAK := hA.of_isPullback_of_field K (algebraMap R K)
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (IsPullback.of_hasPullback _ _)
    (L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  have hsqK := GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_sq_eq_one_of_kernelTrivial K
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))) hAK (𝒰.baseChange f K)
    ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj 𝓛) (h𝓛.pullback _) hK
  have hχ0 : χ₀ ^ 2 = 1 := by
    have e := hχ K
    rw [← e]
    exact hsqK

  refine GoodReductionJacobian.AbelianSchemePropertyBundle.kernelTrivial_of_forall_kernelTrivial_geomFibre_of_isNoetherianRing
    L hA 𝓛 h𝓛 (fun k _ _ φ => ?_)
  let : Algebra R k := φ.toAlgebra
  have hAk := hA.of_isPullback_of_field k φ
    (pullback.snd f (Spec.map (CommRingCat.ofHom φ)))
    (pullback.fst f (Spec.map (CommRingCat.ofHom φ))) (IsPullback.of_hasPullback _ _)
    (L.baseChange (Spec.map (CommRingCat.ofHom φ)))
  refine GoodReductionJacobian.AbelianSchemePropertyBundle.kernelTrivial_of_eulerChar_sq_eq_one k
    (pullback.snd f (Spec.map (CommRingCat.ofHom φ))) (L.baseChange (Spec.map (CommRingCat.ofHom φ))) hAk (𝒰.baseChange f k)
    ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))).obj 𝓛) (h𝓛.pullback _) ?_
  have e := hχ k
  exact (congrArg (fun z : ℤ => z ^ 2) e).trans hχ0
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation open AlgebraicGeometry hiding OModulePresheaf

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing
    {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (K : Type) [Field K] [Algebra R K]
    (hK : KernelTrivial (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (L.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))).obj 𝓛)) :
    KernelTrivial f L 𝓛 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_kernelTrivial_baseChange_field_of_isLocalRing.solution
end
