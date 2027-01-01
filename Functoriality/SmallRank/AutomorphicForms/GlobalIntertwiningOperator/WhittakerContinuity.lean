import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
import Functoriality.SmallRank.LFunctions.Unfolding.CosetRepresentatives
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
import Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover E6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

def RationalSiegelParabolic (n : ℕ) (F : Type) [Field F] : Subgroup (Sp n F) where
  carrier := {g | ∃ a b, g = mS a * nS b}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a * a', _, by rw [mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi, mul_assoc, ← siegelUnipotent_add₂, siegelLevi_mul, mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a⁻¹, _, by rw [_root_.mul_inv_rev, ← siegelUnipotent_neg₂, ← siegelLevi_inv, siegelUnipotent_mul_siegelLevi]⟩
theorem lift_Γ (γ : Sp n F) : prH C M (liftH C M (ιG S0 γ)) ∈ ΓG S0 n := by
  rw [metaplecticProjection_lift]; exact mem_ΓG.2 ⟨γ, rfl⟩
theorem eps_norm (hε : IsEps C M ε) {γ : AdelicMetaplecticGroup C M} (hγ : prH C M γ ∈ ΓG S0 n) : ‖ε γ‖ = 1 := by
  rcases (hε γ hγ).1 with h | h <;> simp [h]
end SymplecticTransfer.GlobalIntertwining
