import Functoriality.SmallRank.Statements.SymplecticTransfer.WhittakerUniqueness
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ExtensionFromFiniteVectors
import Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GammaFactorGrowth
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.KernelNonvanishing
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem kFinite_smul_add {H : Type} [Group H] [TopologicalSpace H] {E : URep H} {K : Set H} (c : ℂ) {u u' : E.E}
    (h : E.IsKFiniteVector K u) (h' : E.IsKFiniteVector K u') : E.IsKFiniteVector K (c • u + u') := by
  unfold URep.IsKFiniteVector at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => E.ρ k u) '' K) ⊔
    Submodule.span ℂ ((fun k => E.ρ k u') '' K)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  simp only [map_add, map_smul]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
    (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem kFinite_zero {H : Type} [Group H] [TopologicalSpace H] {E : URep H} {K : Set H} : E.IsKFiniteVector K 0 := by
  unfold URep.IsKFiniteVector
  refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, -, rfl⟩; simp
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {σ : Submodule ℂ (GA F S0 n → ℂ)}
  {E : URep (SAdicSymplecticGroup F S0 n)} {j : E.E →ₗ[ℂ] (GA F S0 n → ℂ)}
end WhittakerFunctionals
