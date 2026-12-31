import Reciprocity.RegularWeight.Assembly.RegularAlgebraic.FromInteriorCohomology
import Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Main
import Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentationExistence
import Reciprocity.RegularWeight.Assembly.RegularAlgebraic.PolarisedTwist
import Reciprocity.RegularWeight.NumberFields.CMFields.ChineseRemainderElement
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace NonPolarizableAndCovers.Fin0
open RegularReciprocity RegularReciprocity.St
variable (rk : WeightedShifting.SiegelBlockStatements.RkW)
include rk
theorem intS_of_rank_pos (s : Prop) : ∀ n, 0 < n → J.InteriorClassesShiftFamilies s n := WeightedShifting.intS_holds s
theorem geometric_potSemistable_and_deRham (p1 : W0.PotentialAutomorphyAll .pst) : W0.GeoC .pst False ∧ W0.GeoC .dR False := FromInteriorCohomology.geometric_potSemistable_and_deRham (intS_of_rank_pos rk _) ReciprocityAssembly.galoisRepExistsAlmostEverywhere_holds p1
end NonPolarizableAndCovers.Fin0
end
section
namespace NonPolarizableAndCovers.End
open RegularReciprocity RegularReciprocity.St
theorem rkW : WeightedShifting.SiegelBlockStatements.RkW := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq hy e he b
  obtain ⟨P, P', h1, h2, h3⟩ := IntegralDuality.ProjectionMatrixOfIdempotent.proj_mat _ b p k hy.kpos (IntegralDuality.TraceRankEquality.smulHom e)
    (fun Y hY => IntegralDuality.SkewHermitianLocalSpan.skew_lattice_property_of_ew hy he Y hY) (fun Y hY => IntegralDuality.SkewHermitianLocalSpan.projection_idem hy he Y hY) _
    (IntegralDuality.TraceRankEquality.rank_eq hy ι IntegralDuality.chineseRemainderElementExists_of b he)
  exact ⟨P, P', h1, h2, fun Y hY => h3 Y hY⟩
theorem geometric_potSemistable_and_deRham (p1 : W0.PotentialAutomorphyAll .pst) : W0.GeoC .pst False ∧ W0.GeoC .dR False := Fin0.geometric_potSemistable_and_deRham rkW p1
end NonPolarizableAndCovers.End
end
