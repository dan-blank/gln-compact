import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.PureTensors
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.SectionLifting
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalTranslates
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem exists_siegelCosetRepresentatives : ∃ Rp : Set (Sp n F), IsRepsP Rp := by
  let P : Subgroup (Sp n F) :=
    { carrier := {g | ∃ a b, g = mS a * nS b}
      one_mem' := ⟨1, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        exact ⟨_, LA.P_mul a a' b b'⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨_, LA.P_inv a b⟩ }
  obtain ⟨Rp, h⟩ := exists_reps_left P
  refine ⟨Rp, fun γ => ?_⟩
  convert h γ using 3 with r
  exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨a, b, rfl⟩, e⟩, fun ⟨_, ⟨a, b, rfl⟩, e⟩ => ⟨a, b, e⟩⟩
end SymplecticTransfer.GlobalIntertwining
end
end
