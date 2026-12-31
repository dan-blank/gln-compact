import ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.UnramifiedFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PureTensorDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

section loc
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem mem_glIntegers_of_entries_integral (v : RamanujanSelberg.Pl k) (M : GL (Fin N) (v.adicCompletion k))
    (h1 : ∀ a b, M.val a b ∈ v.adicCompletionIntegers k) (h2 : ∀ a b, (M⁻¹).val a b ∈ v.adicCompletionIntegers k) :
    M ∈ RamanujanSelberg.KO v N := by
  let A : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k) := Matrix.of fun a b => ⟨M.val a b, h1 a b⟩
  let B : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k) := Matrix.of fun a b => ⟨(M⁻¹).val a b, h2 a b⟩
  have hAB : A * B = 1 := by
    apply Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective
    show (A * B).map (v.adicCompletionIntegers k).subtype = (1 : Matrix (Fin N) (Fin N) _).map _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact M.mul_inv
  have hBA : B * A = 1 := by
    apply Matrix.map_injective (f := (v.adicCompletionIntegers k).subtype) Subtype.val_injective
    show (B * A).map (v.adicCompletionIntegers k).subtype = (1 : Matrix (Fin N) (Fin N) _).map _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact M.inv_mul
  exact ⟨⟨A, B, hAB, hBA⟩, Units.ext rfl⟩

theorem eventually_cofinite_component_mem_glIntegers (s : RamanujanSelberg.G k N) : ∀ᶠ v in Filter.cofinite, cpt v s ∈ RamanujanSelberg.KO v N := by
  have hent : ∀ (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)), ∀ᶠ v in Filter.cofinite,
      ∀ a b, (M a b).2 v ∈ v.adicCompletionIntegers k := by
    intro M
    simp only [Filter.eventually_all]
    intro a b
    exact (M a b).2.2
  filter_upwards [hent s.val, hent (s⁻¹).val] with v h1 h2
  exact mem_glIntegers_of_entries_integral v (cpt v s) (fun a b => h1 a b) (fun a b => by rw [← map_inv]; exact h2 a b)

end loc
end ArtinGaloisProofs.PureTensorDecomposition
