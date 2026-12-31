import Results.AllFields.Rationality.Main
import Results.AllFields.Rationality.UniqueModels
import Results.AllFields.Rationality.ConverseMixedWeights
import Results.AllFields.Purity.Constituents
import Results.AllFields.Purity.ArithmeticCriterion


namespace SectionsAndComplements.Close.RationalityOfParameters

open MainClauses.ArithmeticGeometry.Purity in
theorem more : UniqueModelsAndConverse :=
  ⟨uniqueModels, converseTraces (st_criterion st_semisimplify st_piece) MainClauses.ArithmeticGeometry.isobaricReciprocity Collection.Top.reciprocity.2.2.2.1⟩

end SectionsAndComplements.Close.RationalityOfParameters
