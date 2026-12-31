import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
def SemilocalMaximalCompact (S0 : Finset (Pl F)) (n : ℕ) : Set (SAdicSymplecticGroup F S0 n) := {g | ((g, 1) : GA F S0 n) ∈ AdelicMaximalCompactSp S0 n}
def Emb (σ : Submodule ℂ (GA F S0 n → ℂ)) (E : URep (SAdicSymplecticGroup F S0 n)) (j : E.E →ₗ[ℂ] (GA F S0 n → ℂ)) : Prop :=
  ∀ u, E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u → j u ∈ σ ∧ IsSmoothKFiniteSp (j u) ∧ ∀ u', E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u' → ∀ g h : SAdicSymplecticGroup F S0 n,
    ∫ x in m.D, j u (x * (g, 1)) * starRingEnd ℂ (j u' (x * (h, 1))) ∂m.μ = inner ℂ (E.ρ h u') (E.ρ g u)
end WhittakerFunctionals
