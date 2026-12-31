import ArtinConjecture.GaloisFields.Families.FamilyCount.Reduction
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem loc_inj {w : RamanujanSelberg.Pl F} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} {T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ)}
    (hT0 : T ≠ 0) (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding w g)) : Function.Injective T := by
  let W : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    funext x
    rw [hTe, hy]
    rfl⟩
  haveI := σ.irr
  rcases eq_bot_or_eq_top W with h | h
  · have hk : LinearMap.ker T = ⊥ := by
      have := congrArg Subrepresentation.toSubmodule h
      exact this
    exact LinearMap.ker_eq_bot.1 hk
  · exfalso
    apply hT0
    have hk : LinearMap.ker T = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact LinearMap.ker_eq_top.1 hk

end ArtinGaloisProofs.FamilyCount
