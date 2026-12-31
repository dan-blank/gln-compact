import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.UnipotentSquareRoots
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
def κ (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) (u : GA F S0 n) : AdelicMetaplecticGroup C M := mH C M 1 * uH C M u
theorem blk {A : Type} [CommRing A] (a : GL (Fin n) A) (b) : (mS a * nS b).val.toBlocks₂₁ = 0 := by
  rw [siegelLevi_mul_siegelUnipotent_val]; simp
end EisensteinContinuation.C
end
end
