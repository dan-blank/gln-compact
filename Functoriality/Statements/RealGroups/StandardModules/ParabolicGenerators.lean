import Functoriality.Statements.RealGroups.StandardModules.SubmoduleValues
open Matrix Finset
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.ArchimedeanIrreducibilityStep
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B LocalHarmonicAnalysis.Lr.P InducedModule.ArchimedeanSimplicity
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem irr_quo {χ : Fin n → 𝕜 → ℂ} {P L : Submodule ℂ (GLFunction n 𝕜)} {Φ} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (hP : IsGK P) (hL : IsGK L)
    (t : IsGKModuleMap (.id _) P L Φ) (on : ∀ y ∈ L, ∃ f ∈ P, Φ f = y) (s : Simp L) : IsIrreducibleAdmissibleLieKModule L := by
  refine ⟨hL, s.1, s.2, fun W WL fW sW => ?_⟩
  obtain ⟨S, hS⟩ := sec hP hL t on
  let 𝓜 : Submodule ℂ (W →ₗ[ℂ] GLFunction n 𝕜) :=
    { carrier := {u | ∀ w : W, u w ∈ L ∧ ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)), u ⟨_, sW k hk w w.2⟩ = Loc.rtL k (u w)}
      zero_mem' := fun w => ⟨zero_mem _, fun _ _ => rfl⟩
      add_mem' := fun a b w => ⟨add_mem (a w).1 (b w).1, fun k hk => by
        simp only [LinearMap.add_apply, map_add, (a w).2 k hk, (b w).2 k hk]⟩
      smul_mem' := fun c _ a w => ⟨L.smul_mem c (a w).1, fun k hk => by
        simp only [LinearMap.smul_apply, map_smul, (a w).2 k hk]⟩ }
  let ev : 𝓜 →ₗ[ℂ] (W →ₗ[ℂ] ℂ) := LinearMap.llcomp ℂ _ _ _ (LinearMap.proj 1 ∘ₗ S) ∘ₗ 𝓜.subtype
  have : FiniteDimensional ℂ 𝓜 := FiniteDimensional.of_injective ev ((injective_iff_map_eq_zero _).2 fun u h =>
    Subtype.ext (LinearMap.ext fun w => by
      have z (w : W) : S (u.1 w) 1 = 0 := LinearMap.congr_fun h w
      have m := hS _ (u.2 w).1
      have : S (u.1 w) = 0 := funext fun g => by
        obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
        have := z ⟨_, sW k hk w w.2⟩
        rw [(u.2 w).2 k hk, show S (Loc.rtL k (u.1 w)) = _ from m.2.2 k hk] at this
        rw [(le m.1).2.2 b k hb, show S (u.1 w) k = 0 by simpa [rt] using this]; simp
      rw [← m.2.1, this, map_zero]; rfl))
  refine ⟨LinearMap.range (TensorProduct.lift 𝓜.subtype), inferInstance, fun T h1 h2 f hf => ?_⟩
  exact ⟨TensorProduct.tmul ℂ ⟨T ∘ₗ W.subtype, fun w => ⟨h1 w w.2, fun k hk => h2 k hk w w.2⟩⟩ ⟨f, hf⟩, rfl⟩
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i) {M : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)}
abbrev Gen (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := UnitaryMaximalCompact 𝕜 (Fin n) ⊕ Matrix (Fin n) (Fin n) 𝕜
variable {o} {a : Gen 𝕜 n → GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜}
end InducedModule.ArchimedeanIrreducibilityStep
end
