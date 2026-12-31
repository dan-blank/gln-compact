import Functoriality.SmallRank.Statements.SymplecticTransfer.BernsteinCentre
import Functoriality.SmallRank.Statements.SymplecticTransfer.Admissibility
import Functoriality.SmallRank.Statements.SymplecticTransfer.VolumeAndSpectrum
import Functoriality.SmallRank.Statements.SymplecticTransfer.WhittakerUniqueness
import Functoriality.SmallRank.Statements.SymplecticTransfer.HarishChandraXiBounds
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FiniteDimensionality
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
def SphericalWhittakerProperties (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ (v : Pl F) (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ), Continuous ψ → ψ ≠ 1 →
    𝔣.Unr → (Antitone fun i => (z i).re) →
      ∃ W ∈ 𝔣.FamilyWhittakerModel ψ z, W ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) ∧ (Unram v ψ → W 1 = 1) ∧
        (∀ W' ∈ 𝔣.FamilyWhittakerModel ψ z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W' = W') → ∃ c : ℂ, W' = c • W) ∧
        Submodule.span ℂ (Set.range fun g => rt g W) = 𝔣.FamilyWhittakerModel ψ z
def GenericAtAllFinitePlaces (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ (v : Pl F) (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v), Continuous ψ → ψ ≠ 1 → GenericWithUniqueness 𝔣 ψ
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
end WhittakerFunctionals
