import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianFibreSectionsOfVeryAmple
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (𝒰 : A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓛).HSucc 𝒰 i) := by
  classical
  have : IsProper f := hA.proper
  have : Smooth f := hA.smooth
  have : GeometricallyIntegral f := hA.geometricallyIntegral
  have hc : L.IsCommutative := fun t x y => L.mul_comm_of_isProper_of_geometricallyIntegral t x y
  obtain ⟨g, hg⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth L
  have := hg
  have hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g := by
    intro s
    refine AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f g s ?_
    refine ⟨(L.one (𝟙 (Spec (CommRingCat.of k)))).1.base s, ?_⟩
    have h1 : ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ f).base s = s := by
      rw [(L.one (𝟙 (Spec (CommRingCat.of k)))).2]; simp
    simpa using h1
  have hfs : 𝓛.FiniteBySections f := by
    obtain ⟨N, 𝔓, hci⟩ := hva
    have := hci
    exact ⟨N, 𝔓, inferInstance⟩
  have hK := (AlgebraicGeometry.Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections
    k f L hc hA g hdim 𝓛 hinv hfs).1
  have hpos0 := GoodReductionJacobian.AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_closedImmersionBySections
    f hA 𝓛 hinv hva k (RingHom.id k)
  rw [AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k f 𝓛 hinv] at hpos0
  exact AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_iso_tensorPow_of_finite_kernelPts_of_finrank_pos
    k f L hc hA 𝓛 hinv hK hpos0 1 Nat.one_pos 𝓛 (Scheme.Modules.tensorPowOneIso 𝓛).symm 𝒰 i
end S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (𝒰 : A.OrderedAffineCover) (i : ℕ) :
    Subsingleton ((OModulePresheaf.ofModules f 𝓛).HSucc 𝒰 i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed.solution
end
