import Results.Clauses.Motives.Chow.Defs
import Results.Clauses.Motives.ChowGeometry.SchemeDimension
import Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace


open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

theorem isPure_of_dimension (K : Type) [Field K] [PerfectField K] (d : ℕ) (Z : Scheme.{0}) (z : Z ⟶ Spec (.of K)) [IsIntegral Z] :
    IsProjective z → topologicalKrullDim Z = d → IsPure d z := by
  rintro ⟨n, e, he, rfl⟩ h
  have := Space.isProper K n
  exact ⟨⟨n, e, he, rfl⟩, Dimension.exists_dense_smooth _ d h⟩

end MainClauses.ArithmeticGeometry.Chow
