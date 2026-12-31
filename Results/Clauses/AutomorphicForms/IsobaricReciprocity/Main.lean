import Results.Clauses.AutomorphicForms.IsobaricReciprocity.Assembly
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.GeometricDirectSum
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.WeilDeligneDirectSum
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.FontaineDirectSum
import GaussianModel.RankTwo.CombinedTheorems


namespace MainClauses.ArithmeticGeometry

open IsobaricReciprocityDirectSums in
theorem isobaricReciprocity : IsobaricReciprocity :=
  glue Collection.Top.reciprocity.1 Collection.Top.reciprocity.2.2.2.2.1 Collection.Top.reciprocity.2.2.2.2.2
    Collection.TransferMainTheorems.semisimple.1 st_decompose st_assemble st_semisimple
    st_charpoly st_brauerNesbitt frobeniusSemisimpleDirectSum_holds st_par st_geometric st_weights st_exists st_away st_above

theorem isobaricIndependence : IsobaricIndependence := IsobaricReciprocityDirectSums.independence isobaricReciprocity

end MainClauses.ArithmeticGeometry
