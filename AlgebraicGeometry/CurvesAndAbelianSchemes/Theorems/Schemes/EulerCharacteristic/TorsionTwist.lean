import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomialMonoidal
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_tensor_eq_of_tensorPow_iso_unit


noncomputable section

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace EulerCharTorsionTwist

def tensorPowAddIso {X : Scheme.{u}} (L : X.Modules) (a : ℕ) :
    (b : ℕ) → (L.tensorPow (a + b) ≅ L.tensorPow a ⊗ L.tensorPow b)
  | 0 => (ρ_ (L.tensorPow a)).symm
  | b + 1 => whiskerRightIso (tensorPowAddIso L a b) L ≪≫ α_ _ _ _

section Transport

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

def homOfModulesMap {M N : V.Modules} (φ : M ⟶ N) :
    OModulePresheaf.Hom (OModulePresheaf.ofModules π M) (OModulePresheaf.ofModules π N) where
  app U :=
    letI iA : Algebra R Γ(V, U) := Scheme.TwoAffineOpenCover.algebraOfHom π U
    letI iM : Module R Γ(M, U) := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M U
    letI iN : Module R Γ(N, U) := Scheme.TwoAffineOpenCover.moduleSectionsOfHom π N U
    { toFun := fun x => φ.app U x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        change φ.app U ((algebraMap R Γ(V, U) r) • x) = (algebraMap R Γ(V, U) r) • φ.app U x
        exact Scheme.Modules.Hom.app_smul _ _ _ }
  app_smul U a x := Scheme.Modules.Hom.app_smul φ a x
  naturality {U U'} h := by
    refine LinearMap.ext fun x => ?_
    change φ.app U (M.presheaf.map (homOfLE h).op x) = N.presheaf.map (homOfLE h).op (φ.app U' x)
    have hnat := φ.mapPresheaf.naturality (homOfLE h).op
    exact ConcreteCategory.congr_hom hnat x

theorem eulerChar_ofModules_eq_of_iso [IsSeparated π] {M N : V.Modules} (e : M ≅ N)
    (K : V.OrderedAffineCover) :
    (OModulePresheaf.ofModules π M).eulerChar K = (OModulePresheaf.ofModules π N).eulerChar K := by
  have hbij : ∀ U : V.affineOpens, Function.Bijective ((homOfModulesMap π e.hom).toAffHom.app U) := by
    intro U
    rw [OModulePresheaf.Hom.toAffHom_app]
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y => e.inv.app U.1 y, fun x => ?_, fun y => ?_⟩
    · change (e.hom.app U.1 ≫ e.inv.app U.1) x = x
      rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
    · change (e.inv.app U.1 ≫ e.hom.app U.1) y = y
      rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl
  obtain ⟨⟨e0⟩, hS⟩ :=
    OModulePresheaf.AffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective (homOfModulesMap π e.hom).toAffHom hbij K
  rw [OModulePresheaf.eulerChar_def, OModulePresheaf.eulerChar_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  cases i with
  | zero => rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero]; exact e0.finrank_eq
  | succ j =>
    obtain ⟨ej⟩ := hS j
    rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ]; exact ej.finrank_eq

end Transport

end EulerCharTorsionTwist

theorem solution
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (M : V.Modules)
    (hc : (OModulePresheaf.ofModules π M).IsCoherent) (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (Y : TopologicalSpace.Closeds V) (hY : (OModulePresheaf.ofModules π M).SupportedIn Y)
    (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (n : ℕ) (hn : 0 < n) (e : L.tensorPow n ≅ 𝟙_ V.Modules) :
    (OModulePresheaf.ofModules π (M ⊗ L)).eulerChar K = (OModulePresheaf.ofModules π M).eulerChar K := by
  obtain ⟨p, -, hp⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq_monoidalV2
      π K M hc hq Y hY d hd L hL

  have hper : ∀ i : ℕ, p.eval ((i + n : ℕ) : ℚ) = p.eval ((i : ℕ) : ℚ) := fun i => by
    rw [← hp, ← hp]
    exact congrArg (fun z : ℤ => (z : ℚ)) (EulerCharTorsionTwist.eulerChar_ofModules_eq_of_iso π
      (whiskerLeftIso M (EulerCharTorsionTwist.tensorPowAddIso L i n ≪≫ whiskerLeftIso (L.tensorPow i) e ≪≫ ρ_ _)) K)
  have hmul : ∀ j : ℕ, p.eval ((j * n : ℕ) : ℚ) = p.eval ((0 : ℕ) : ℚ) := by
    intro j
    induction j with
    | zero => rw [Nat.zero_mul]
    | succ j ih => rw [Nat.succ_mul, hper, ih]
  have hpc : p = Polynomial.C (p.eval ((0 : ℕ) : ℚ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ((j * n : ℕ) : ℚ)) ?_ ?_
    · intro a b h
      have h2 : ((a * n : ℕ) : ℚ) = ((b * n : ℕ) : ℚ) := h
      have h' : a * n = b * n := by exact_mod_cast h2
      exact Nat.eq_of_mul_eq_mul_right hn h'
    · intro j
      show p.eval ((j * n : ℕ) : ℚ) = (Polynomial.C (p.eval ((0 : ℕ) : ℚ))).eval ((j * n : ℕ) : ℚ)
      rw [Polynomial.eval_C, hmul]
  have h1 := hp 1
  have h0 := hp 0
  rw [hpc, Polynomial.eval_C] at h1 h0
  have h10 : (OModulePresheaf.ofModules π (M ⊗ L.tensorPow 1)).eulerChar K =
      (OModulePresheaf.ofModules π (M ⊗ L.tensorPow 0)).eulerChar K := by
    exact_mod_cast h1.trans h0.symm
  calc (OModulePresheaf.ofModules π (M ⊗ L)).eulerChar K
      = (OModulePresheaf.ofModules π (M ⊗ L.tensorPow 1)).eulerChar K :=
        EulerCharTorsionTwist.eulerChar_ofModules_eq_of_iso π (whiskerLeftIso M (Scheme.Modules.tensorPowOneIso L).symm) K
    _ = (OModulePresheaf.ofModules π (M ⊗ L.tensorPow 0)).eulerChar K := h10
    _ = (OModulePresheaf.ofModules π M).eulerChar K :=
        EulerCharTorsionTwist.eulerChar_ofModules_eq_of_iso π (ρ_ M) K
end
end S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_tensor_eq_of_tensorPow_iso_unit
end FermatProofs
section


universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.eulerChar_ofModules_tensor_eq_of_tensorPow_iso_unit
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (M : V.Modules)
    (hc : (OModulePresheaf.ofModules π M).IsCoherent) (hq : (OModulePresheaf.ofModules π M).IsQuasicoherent)
    (Y : TopologicalSpace.Closeds V) (hY : (OModulePresheaf.ofModules π M).SupportedIn Y)
    (d : ℕ) (hd : topologicalKrullDim Y ≤ d)
    (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (n : ℕ) (hn : 0 < n) (e : L.tensorPow n ≅ 𝟙_ V.Modules) :
    (OModulePresheaf.ofModules π (M ⊗ L)).eulerChar K = (OModulePresheaf.ofModules π M).eulerChar K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_tensor_eq_of_tensorPow_iso_unit.solution
end
