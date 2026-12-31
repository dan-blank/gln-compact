import Results.Clauses.NumberFields.ReciprocityModels.Hypotheses
import Results.Clauses.NumberFields.ReciprocityModels.CuspForms
import Results.Clauses.NumberFields.ReciprocityModels.LocalFactors
import Results.Clauses.NumberFields.ReciprocityModels.GlobalFactors
import Results.Clauses.NumberFields.ReciprocityModels.RamanujanGrandRiemann
import Results.Clauses.NumberFields.ReciprocityModels.GaloisComparison
import Results.Clauses.NumberFields.ReciprocityModels.ArtinRepresentations
import Results.Clauses.NumberFields.ReciprocityModels.AdicReciprocity


open MainClauses.ArithmeticGeometry.Model

theorem MainClauses.ArithmeticGeometry.models : MainClauses.ArithmeticGeometry.Models := glue inputs s_forms s_local s_global s_transfer s_galois s_artin s_grand

theorem MainClauses.ArithmeticGeometry.modelsAdic : MainClauses.ArithmeticGeometry.ModelsAdic := ⟨MainClauses.ArithmeticGeometry.models, fun _ _ _ L F _ _ ℓ r _ ι => adic inputs (s_forms inputs) L F ℓ r ι⟩
