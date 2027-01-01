import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.StabilizerOfDualNumberPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerOfTensorPower
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_pullbackSection_eq_zero_and_pullbackSection_ne_zero_of_iso_tensorPow_of_kernelTrivial


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (P : Spec (CommRingCat.of (DualNumber k)) ⟶ A)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (hP0 : P ≠ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) s = 0 ∧
        Scheme.Modules.pullbackSection P s ≠ 0 := by
  by_contra H
  push Not at H
  have hoι : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap,
      Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let ι := Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))
  let o := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
  let P' : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f := ⟨P, hP⟩
  let aε : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P), by
      rw [Category.assoc, Category.assoc, hP, hoι, Category.comp_id]⟩
  let : Group (SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) f) :=
    L.pointGroup (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
  have h2 : L.IsInStabilizer (𝓛₀.tensorPow 2) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P' * aε⁻¹) :=
    AlgebraicGeometry.Polarisation.isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber
      k f L hc hA 𝓛₀ h𝓛₀ hpos 2 n le_rfl (by omega) 𝓝 e P' aε rfl H
  have h3 : L.IsInStabilizer (𝓛₀.tensorPow 3) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P' * aε⁻¹) :=
    AlgebraicGeometry.Polarisation.isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp_dualNumber
      k f L hc hA 𝓛₀ h𝓛₀ hpos 3 n (by norm_num) (by omega) 𝓝 e P' aε rfl H
  have k2 := GoodReductionJacobian.RelativeGroupLaw.isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
      k f L hc hA 𝓛₀ h𝓛₀ 2 (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P' * aε⁻¹) h2
  have k3 := GoodReductionJacobian.RelativeGroupLaw.isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
      k f L hc hA 𝓛₀ h𝓛₀ 3 (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) (P' * aε⁻¹) h3

  have e2 : (P' * aε⁻¹) ^ 2 = 1 :=
    hK (DualNumber k) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) _
      ((AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit
        k f L 𝓛₀ h𝓛₀ (DualNumber k) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) _).mp k2)
  have e3 : (P' * aε⁻¹) ^ 3 = 1 :=
    hK (DualNumber k) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) _
      ((AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit
        k f L 𝓛₀ h𝓛₀ (DualNumber k) (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) _).mp k3)
  have hv1 : P' * aε⁻¹ = 1 := by
    have : P' * aε⁻¹ = (P' * aε⁻¹) ^ 3 * ((P' * aε⁻¹) ^ 2)⁻¹ := by group
    rw [this, e2, e3]; group
  have hPa : P' = aε := mul_inv_eq_one.mp hv1
  exact hP0 (congrArg Subtype.val hPa)
end S_AlgebraicGeometry_Polarisation_exists_pullbackSection_eq_zero_and_pullbackSection_ne_zero_of_iso_tensorPow_of_kernelTrivial
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_pullbackSection_eq_zero_and_pullbackSection_ne_zero_of_iso_tensorPow_of_kernelTrivial
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (P : Spec (CommRingCat.of (DualNumber k)) ⟶ A)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (hP0 : P ≠ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ P) s = 0 ∧
        Scheme.Modules.pullbackSection P s ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_pullbackSection_eq_zero_and_pullbackSection_ne_zero_of_iso_tensorPow_of_kernelTrivial.solution
end
