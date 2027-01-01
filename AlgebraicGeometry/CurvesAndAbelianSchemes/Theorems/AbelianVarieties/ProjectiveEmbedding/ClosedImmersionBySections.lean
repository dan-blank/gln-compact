import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerSeparatesPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.DualNumberCriterion
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n) :
    Scheme.Modules.ClosedImmersionBySections 𝓝 f := by

  obtain ⟨N₀, σ, U, hU, hfr⟩ :=
    AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
      k f L hc hA 𝓛₀ h𝓛₀ hpos n (by omega) 𝓝 e

  have h𝓝 : Scheme.Modules.IsInvertible 𝓝 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨V, hx, ⟨i⟩⟩ := (h𝓛₀.tensorPow_monoidalV2 n).exists_trivialization x
    exact ⟨V, hx, ⟨(Scheme.Modules.pullback V.ι).mapIso e ≪≫ i⟩⟩
  have : IsProper f := hA.proper
  have hfin := AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper k f 𝓝 h𝓝
  have hne : Nonempty A := by
    obtain ⟨a, -⟩ := (hA.connectedFibres ⟨⊥, Ideal.isPrime_bot⟩).nonempty
    exact ⟨a⟩

  obtain ⟨N, 𝔓, hσ⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_projPresentation_isSectionBasis_of_finite_sections_of_forall_exists_isFrameOn
      k f hne 𝓝 h𝓝 hfin (fun x => by
        have hx : x ∈ (iSup U : A.Opens) := by rw [hU]; trivial
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨σ i, U i, hi, hfr i⟩)
  refine ⟨N, 𝔓, ?_⟩

  exact AlgebraicGeometry.isClosedImmersion_of_isProper_of_forall_dualNumber_comp_eq k f (ProjSpace.π k N) 𝔓.toProj
    𝔓.toProj_π
    (fun P Q hP hQ h =>
      AlgebraicGeometry.Polarisation.ProjPresentation.eq_of_comp_toProj_eq_of_isSectionBasis_of_iso_tensorPow_of_kernelTrivial_of_four_le
        k f L hc hA 𝓛₀ h𝓛₀ hK hpos n hn 𝓝 e 𝔓 hσ P Q hP hQ h)
end S_AlgebraicGeometry_Polarisation_closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n) :
    Scheme.Modules.ClosedImmersionBySections 𝓝 f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_closedImmersionBySections_of_iso_tensorPow_of_kernelTrivial_of_finrank_pos.solution
end
