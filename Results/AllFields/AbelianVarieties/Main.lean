import Results.AllFields.AbelianVarieties.CechKernel
import Results.AllFields.AbelianVarieties.CechClass
import Results.AllFields.AbelianVarieties.MultiplicationOnCohomology
import Results.AllFields.AbelianVarieties.TorsionCharacterClasses
import Results.AllFields.AbelianVarieties.TateModuleDuality
import Results.AllFields.AbelianVarieties.Projectivity
import Results.AllFields.AbelianVarieties.NeronOggShafarevich
import Results.AllFields.AbelianVarieties.TateModuleConstituents
import Results.AllFields.AbelianVarieties.InertiaAndWeights
import Results.AllFields.AbelianVarieties.FormsAndFamilies
import Results.AllFields.AbelianVarieties.Assembly
import Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements
import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.AbelGeometry

theorem result : Result :=
  have h := MainClauses.ArithmeticGeometry.Field.abelianVarieties.2 AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings
  have one := (h.2 (MainClauses.AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation AbelianMotives.ClassicalResults₂.MainTheorems₄.abelian_main_theorem_ell_two)).2
  over_of h.1 one (st_comparison (st_level cechCohomologyIsKernel_holds cechClassAdditiveNatural_holds) st_kill) st_projective st_local st_reduction (st_parts h.1) st_weights (st_forms one)

end MainClauses.ArithmeticGeometry.AbelGeometry
