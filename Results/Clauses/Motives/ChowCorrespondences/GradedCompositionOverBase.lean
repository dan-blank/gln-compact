import Results.Clauses.Motives.ChowCorrespondences.GradedGaloisDescent
import Results.Clauses.Motives.HomologicalMotives.ChowStatement


namespace MainClauses.ArithmeticGeometry.Chow

theorem roofs_of (sheets : SheetsOfFiniteMap) (compose : GradedCorrespondenceComposition) (descent : GradedCorrespondenceDescent) : Roofs :=
  fun k X Y r c => ⟨(descent k X Y r).1 c, fun _ _ c' => GradedGaloisDescent.comp sheets compose descent c c'⟩

end MainClauses.ArithmeticGeometry.Chow
