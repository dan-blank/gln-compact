import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticDefs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
def UnipotentQuotientCompact (S0 : Finset (Pl F)) (n : ℕ) : Prop :=
  ∀ j : MaximalParabolicIndex n, ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j.1)) ν E
def CuspFormsRapidDecay (l : LeviMeasureData F S0 n) : Prop := ∀ ρ, l.Cusp ρ → ∀ φ ∈ ρ, IsSmoothKFiniteGL (ex φ) → ∀ a, Rapid (rt a φ)
variable (m : SymplecticMeasureData F S0 n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
def All (P : Data (AdelicMetaplecticGroup C M) → Prop) : Prop := ∀ ρ, l.Cusp ρ → ∀ du f, Sec C M ρ du f → ∀ S : Setup C M,
  P (dataOf m l ε ρ f S)
end EisensteinContinuation.C
