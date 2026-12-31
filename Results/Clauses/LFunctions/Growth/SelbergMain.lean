import Results.Clauses.LFunctions.Growth.Families
import Results.Clauses.LFunctions.Growth.SelbergOrthogonality


open MainClauses.ArithmeticGeometry.Growth in
theorem MainClauses.ArithmeticGeometry.Growth.selbergClass : MainClauses.ArithmeticGeometry.Growth.SelbergClass :=
  ⟨MainClauses.ArithmeticGeometry.words, fun _ _ => families isSelberg, exists_rational, fun _ _ one => ⟨orthogonality one, factorisation one⟩⟩
