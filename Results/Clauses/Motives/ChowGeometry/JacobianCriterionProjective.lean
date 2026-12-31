import Results.Clauses.Motives.Correspondences.GeometricSteps
import Results.Clauses.Motives.ChowGeometry.JacobianCriterion


open AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

theorem st_etale : St_etale := fun K _ d _ φ U _ _ _ s hs h =>
  have : SmoothOfRelativeDimension d (Space.π K d) := DeRhamComparison.smooth_proj K d
  Jacobian.etale_near d (Space.π K d) φ U s hs h

end MainClauses.ArithmeticGeometry.Chow
