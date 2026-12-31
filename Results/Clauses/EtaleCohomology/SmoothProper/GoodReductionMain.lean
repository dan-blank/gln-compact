import Results.Clauses.EtaleCohomology.SmoothProper.InertiaGoodReduction
import Results.Clauses.EtaleCohomology.SmoothProper.UnramifiedPlaces
import Results.Clauses.EtaleCohomology.SmoothProper.ProperBaseChange
import Results.Clauses.Schemes.Modifications.ProjectiveSpaceComparison


namespace MainClauses.ArithmeticGeometry.Proper

theorem goodReduction_of_hasseWeilSerre : HasseWeilSerre → GoodReduction :=
  goodReduction_of (inertia fun _ _ _ _ _ _ u _ f _ => pbc u f) shrink

end MainClauses.ArithmeticGeometry.Proper
