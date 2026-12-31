import Results.Clauses.NumberFields.HasseWeilTransport.VarietiesSatoTate
import Results.Clauses.NumberFields.HasseWeilTransport.GaloisRepresentations
import Results.Clauses.NumberFields.HasseWeilTransport.Factors
import Results.Clauses.NumberFields.HasseWeilTransport.Varieties
import Results.Clauses.NumberFields.ReciprocityModels.Main
import Results.Clauses.LFunctions.Growth.Main
import Results.Clauses.LFunctions.Growth.SelbergMain


namespace MainClauses.ArithmeticGeometry.Field

theorem inputs : HasseWeilTransportHypotheses := ⟨modelsAdic, Growth.result, Growth.selbergClass⟩

theorem result : Result := glue inputs st_galois st_factors st_geometry

end MainClauses.ArithmeticGeometry.Field
