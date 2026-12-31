import Results.Clauses.AutomorphicForms.Transfer.UnitaryCyclicDescent
import Results.Clauses.AutomorphicForms.Transfer.CyclicInductionCriterion


theorem MainClauses.ArithmeticGeometry.Transfer.s_descent : MainClauses.ArithmeticGeometry.Transfer.St_descent := fun D H g c k K _ _ d s σ η C =>
  ⟨MainClauses.ArithmeticGeometry.Transfer.exists_isBaseChange_iff_conj_eq D H g c k K d s σ η C, MainClauses.ArithmeticGeometry.Transfer.exists_isInduction_iff_twist_eq D H c k K d s σ η C⟩
