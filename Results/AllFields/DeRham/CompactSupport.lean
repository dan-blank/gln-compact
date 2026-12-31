import Results.AllFields.DeRham.CompactSupportReduction
import Results.AllFields.DeRham.MayerVietoris
import Results.AllFields.DeRham.ClosedCoverDescent
import Results.AllFields.DeRham.ClosedPieces
import Results.AllFields.DeRham.Subquotients
import Results.AllFields.DeRham.BarComplexes
import Results.AllFields.DeRham.PeriodSheafWeights
import Results.AllFields.DeRham.BlowupCharts
import Results.AllFields.DeRham.FramedStrata
import Results.AllFields.DeRham.Points
import Results.AllFields.DeRham.FramedCover
import Results.AllFields.DeRham.UnionBaseChange
import Results.AllFields.DeRham.Finiteness
import Results.AllFields.DeRham.IntegralModels
import Results.AllFields.DeRham.LatticeWeights
import Results.AllFields.DeRham.Unions
import Results.AllFields.DeRham.Double
import Results.AllFields.DeRham.InjectionIntoDouble


namespace MainClauses.ArithmeticGeometry.Mixed

theorem compact_support_isDeRham : St_Core :=
  Dr.core Dr.glue Dr.kernel Dr.sum Dr.charts Dr.points Dr.descent Dr.patch Dr.cover Dr.weights Dr.stable Dr.fin Dr.model Dr.overQp Dr.union Dr.double
    Dr.into Dr.under

end MainClauses.ArithmeticGeometry.Mixed
