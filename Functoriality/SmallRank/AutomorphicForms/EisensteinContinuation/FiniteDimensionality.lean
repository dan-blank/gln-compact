import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.GenuineBumpFunction
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {ρ ρ' : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable (S0 n) in
def LeviMaximalCompact : Subgroup (NormOneAdelicGL F S0 n) := (AdelicMaximalCompactSubgroup S0 n).comap (adelicSiegelLeviHom.comp (G1 F S0 (Fin n)).subtype)
def InAdmL (l : LeviMeasureData F S0 n) : Prop := ∀ ρ, l.Cusp ρ → ∀ T : Submodule ℂ (LeviMaximalCompact (F := F) S0 n → ℂ),
  FiniteDimensional ℂ T → ∃ W : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ), FiniteDimensional ℂ W ∧
    ∀ φ ∈ ρ, (∀ a, (fun κ : LeviMaximalCompact S0 n => φ (a * κ.1)) ∈ T) → φ ∈ W
theorem KL_mem (κ : LeviMaximalCompact (F := F) S0 n) (k : MetaplecticMaximalCompact C M) : prH C M (mH C M κ.1.1 * k.1) ∈ AdelicMaximalCompactSp S0 n := by
  rw [metaplecticProjection_mul, metaplecticProjection_leviLift]; exact mul_mem_KA κ.2 k.2
def LeviCompactRestriction₂ (k : MetaplecticMaximalCompact C M) : (MetaplecticMaximalCompact C M → ℂ) →ₗ[ℂ] (LeviMaximalCompact (F := F) S0 n → ℂ) := LinearMap.pi fun κ =>
  (γH C M κ.1.1 * ad (rh n) κ.1.1)⁻¹ • LinearMap.proj ⟨_, KL_mem κ k⟩
theorem res_type {w : AdelicMetaplecticGroup C M → ℂ} (g : Gen w) (hN : IsSiegelUnipotentInvariant w) (he : IsFixedByIdempotent f w) (k : MetaplecticMaximalCompact C M) (a : NormOneAdelicGL F S0 n) :
    (fun κ : LeviMaximalCompact S0 n => metaplecticLeviRestriction w k.1 (a * κ.1)) ∈ (𝒯 f).map (LeviCompactRestriction₂ k) := by
  refine ⟨_, Submodule.smul_mem _ (γH C M a.1 * ad (rh n) a.1)⁻¹ (he (mH C M a.1)), funext fun κ => ?_⟩
  have := congrFun (Psi_leviLift_mul g hN κ.1.1 k.1) a.1
  rw [Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul] at this
  rw [res_Psi]
  change (γH C M κ.1.1 * ad (rh n) κ.1.1)⁻¹ * Psi w (mH C M κ.1.1 * k.1) a.1 = Psi w k.1 (a.1 * κ.1.1)
  rw [this, inv_mul_cancel_left₀ (mul_ne_zero (E4.γH_ne _) (ad_ne _ _))]
theorem W_true (hn : 1 ≤ n) : 𝒲 ρ f true = 𝒲 (E6.starρ ρ) f false :=
  Submodule.ext fun _ => and_congr_left fun _ => E6.sec_star_iff hn
end EisensteinContinuation.D
