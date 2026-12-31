import Results.Clauses.LFunctions.Growth.Families
import Results.Clauses.LFunctions.Growth.IsobaricSums
import Results.Clauses.LFunctions.Growth.FunctorialProduct
import Results.Clauses.LFunctions.Growth.VerticalStrips


open MainClauses.ArithmeticGeometry.Growth in
theorem MainClauses.ArithmeticGeometry.Growth.result : MainClauses.ArithmeticGeometry.Growth.Result :=
  ⟨MainClauses.ArithmeticGeometry.words, exponents_main, allSums strips, allPairs, fun _ _ => families (moderate strips)⟩
