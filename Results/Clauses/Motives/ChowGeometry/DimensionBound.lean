import Results.Clauses.Motives.Correspondences.GeometricSteps
import Results.Clauses.Motives.ChowGeometry.SchemeDimension
import Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace


open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

theorem st_dimension : St_dimension := by
  rintro K _ d Z z ⟨⟨n, e, _, rfl⟩, U, hU, _⟩
  have := Space.isProper K n
  rw [← Dimension.dense (e ≫ Space.π K n) U U.isOpen hU]
  exact Dimension.smooth_le (U.ι ≫ e ≫ Space.π K n) d

end MainClauses.ArithmeticGeometry.Chow
