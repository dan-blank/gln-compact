import Results.AllFields.TensorInduction.Reciprocity
import Results.AllFields.LHomomorphisms.ExamplesMain
import Results.Clauses.LFunctions.Growth.Main


open MainClauses.ArithmeticGeometry.Rest.TensorInduction₂ in
theorem MainClauses.ArithmeticGeometry.Rest.TensorInduction₂.result : Result :=
  ⟨Ex.result, Growth.result.2.2.1, character, lifts Ex.st, afterTransfers Ex.st, galois Ex.st⟩
