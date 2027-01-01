import ArtinConjecture.GaloisFields.Statements.CohomologyModel.Basic
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.GeneralLinearGeometry
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeLevelConjugation

section lat
variable {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) (n : ℕ)

theorem mem_integralGL_iff_entries₂ {g : GL (Fin n) (v.adicCompletion K)} : g ∈ RamanujanSelberg.KO v n ↔
    (∀ i j, g.val i j ∈ v.adicCompletionIntegers K) ∧ ∀ i j, (g⁻¹).val i j ∈ v.adicCompletionIntegers K := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨fun i j => (P.val i j).2, fun i j => by rw [← map_inv]; exact ((P⁻¹).val i j).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j => ⟨_, h1 i j⟩, fun i j => ⟨_, h2 i j⟩, ?_, ?_⟩, Units.ext (Matrix.ext fun _ _ => rfl)⟩
    · apply Matrix.map_injective (f := (v.adicCompletionIntegers K).subtype) Subtype.val_injective
      exact Matrix.map_mul.trans (g.mul_inv.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    · apply Matrix.map_injective (f := (v.adicCompletionIntegers K).subtype) Subtype.val_injective
      exact Matrix.map_mul.trans (g.inv_mul.trans (Matrix.map_one _ (map_zero _) (map_one _)).symm)

theorem isOpen_integralGL_adicCompletion : IsOpen (RamanujanSelberg.KO v n : Set (GL (Fin n) (v.adicCompletion K))) := by
  have hO : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := Valued.isOpen_valuationSubring _
  have hM : IsOpen {m : Matrix (Fin n) (Fin n) (v.adicCompletion K) | ∀ i j, m i j ∈ v.adicCompletionIntegers K} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO.preimage ((continuous_apply j).comp (continuous_apply i))
  have := (hM.preimage Units.continuous_val).inter (hM.preimage Units.continuous_coe_inv)
  convert this using 1
  ext g
  exact mem_integralGL_iff_entries₂ v n

end lat
end ArtinGaloisProofs.HeckeLevelConjugation
