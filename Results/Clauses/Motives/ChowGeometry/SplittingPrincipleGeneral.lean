import Results.Clauses.Motives.ChowGeometry.SplittingPrinciple
import Results.Clauses.Motives.CorrespondenceRing.CompositionSteps


namespace MainClauses.ArithmeticGeometry.Chow

theorem st_flag' (graph : St_graph) : St_flag' := fun _ _ _ _ _ _ e _ smooth _ b prime => SplittingPrinciple.flag graph e smooth b prime

end MainClauses.ArithmeticGeometry.Chow
