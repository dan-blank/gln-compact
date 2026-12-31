import Results.Clauses.NumberFields.HasseWeilTransport.Main
import Results.Clauses.AbelianVarieties.AbstractNumberField.FromModel
import Results.Clauses.AbelianVarieties.Modularity.Main


namespace MainClauses.ArithmeticGeometry.Field

open MainClauses.AbelianCuspForms in
theorem abelianVarieties : AbelianVarieties ∧ (Faltings → CitedAbelianVarietyFacts ∧ (TheoremB 2 → WeightsZeroOneIffAbelianVarieties)) :=
  have h := abelian_of inputs st_galois st_factors AbelianModularity.result.2.1 (fun _ _ _ _ _ _ _ t _ _ _ ρ p => hasWeights_iff t ρ p) result
  ⟨h, fun f => ⟨(AbelianModularity.result.2.2 f).1, fun b => ⟨h.2.1 ((AbelianModularity.result.2.2 f).2 b), (AbelianModularity.result.2.2 f).2 b⟩⟩⟩

end MainClauses.ArithmeticGeometry.Field
