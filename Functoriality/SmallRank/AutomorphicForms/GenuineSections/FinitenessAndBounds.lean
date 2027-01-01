import Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.E4
open AdelicSymplecticBasics GlobalWeilRepresentation AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
  {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
abbrev CoverMaximalCompact (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) : Set (AdelicMetaplecticGroup C M) := {k | prH C M k ∈ AdelicMaximalCompactSp S0 n}
abbrev CompactTranslateSpan (f : AdelicMetaplecticGroup C M → ℂ) := Submodule.span ℂ ((fun k => rt k f) '' CoverMaximalCompact C M)
end SymplecticTransfer.E4
