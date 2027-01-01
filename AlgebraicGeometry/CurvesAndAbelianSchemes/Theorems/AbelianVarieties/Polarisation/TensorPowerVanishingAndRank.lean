import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompact
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos_u0


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (n : ℕ) (hn : 0 < n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n) :
    letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    (∀ (𝒰 : A.OrderedAffineCover) (i : ℕ), Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒰 i)) ∧
      Module.finrank k Γ(𝓝, ⊤) = n ^ g * Module.finrank k Γ(𝓜, ⊤) := by
  let : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
  let : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
  refine ⟨fun 𝒰 i =>
    AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos
      k f L hc hA 𝓜 h𝓜 hK hpos n hn 𝓝 e 𝒰 i, ?_⟩

  have : IsProper f := hA.proper
  have : CompactSpace ↥A := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨𝒦⟩ := AlgebraicGeometry.Scheme.OrderedAffineCover.nonempty_of_compactSpace A

  obtain ⟨χ₁, hχ⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_forall_eulerChar_tensorPow_eq_mul_pow k f L hc hA g 𝒦 𝓜 h𝓜

  have vn : ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules f (𝓜.tensorPow n)).HSucc 𝒦 i) := fun i =>
    AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos
      k f L hc hA 𝓜 h𝓜 hK hpos n hn (𝓜.tensorPow n) (Iso.refl _) 𝒦 i
  have v1 : ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules f (𝓜.tensorPow 1)).HSucc 𝒦 i) := fun i =>
    AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos
      k f L hc hA 𝓜 h𝓜 hK hpos 1 one_pos (𝓜.tensorPow 1) (Iso.refl _) 𝒦 i

  have hN : ((Module.finrank k Γ(𝓝, ⊤) : ℕ) : ℤ) = χ₁ * (n : ℤ) ^ g :=
    (AlgebraicGeometry.OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
      f (𝓜.tensorPow n) 𝓝 e 𝒦 vn).trans (hχ n)
  have hM : ((Module.finrank k Γ(𝓜, ⊤) : ℕ) : ℤ) = χ₁ * ((1 : ℕ) : ℤ) ^ g :=
    (AlgebraicGeometry.OModulePresheaf.finrank_sections_eq_eulerChar_of_iso_of_forall_subsingleton_HSucc
      f (𝓜.tensorPow 1) 𝓜 (Scheme.Modules.tensorPowOneIso 𝓜).symm 𝒦 v1).trans (hχ 1)
  have hZ : ((Module.finrank k Γ(𝓝, ⊤) : ℕ) : ℤ) = ((n ^ g * Module.finrank k Γ(𝓜, ⊤) : ℕ) : ℤ) := by
    rw [hN, Nat.cast_mul, Nat.cast_pow, hM]; push_cast; ring
  exact_mod_cast hZ
end S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos_u0
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓜, ⊤))
    (n : ℕ) (hn : 0 < n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow n) :
    letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k Γ(𝓜, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    letI : Module k Γ(𝓝, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
    (∀ (𝒰 : A.OrderedAffineCover) (i : ℕ), Subsingleton ((OModulePresheaf.ofModules f 𝓝).HSucc 𝒰 i)) ∧
      Module.finrank k Γ(𝓝, ⊤) = n ^ g * Module.finrank k Γ(𝓜, ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos_u0.solution
end
