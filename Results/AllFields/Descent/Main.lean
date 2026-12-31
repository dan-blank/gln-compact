import Results.AllFields.Descent.CuspFormsAlongModels
import Results.AllFields.Descent.BaseChangeInduction
import Results.AllFields.Descent.GaloisTheory
import Results.AllFields.Descent.GaloisArtinRepresentations
import Results.AllFields.Descent.TrivialBaseChange
import Results.AllFields.Descent.Descent
import Results.AllFields.Descent.ArtinType
import Results.AllFields.Descent.FontaineMazur
import Results.AllFields.Descent.PlacesAwayFromEll
import Results.AllFields.Descent.PlacesAboveEll
import Results.AllFields.Descent.WeightMonodromy


theorem MainClauses.ArithmeticGeometry.DescentOverNumberFields.result : MainClauses.ArithmeticGeometry.DescentOverNumberFields.Result :=
  glue st_along st_sums st_moves st_fields st_gal st_trivial st_descent st_artin st_fontaineMazur st_away st_above st_weight
