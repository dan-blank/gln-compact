import Results.AllFields.WeightFiltration.Assembly
import Results.AllFields.NormalCone.Conic
import Results.AllFields.NormalCrossings.Resolution
import Results.AllFields.NormalCone.Deformation
import Results.AllFields.NormalCone.Existence
import Results.AllFields.DeRham.CohomologyOfPairs
import Results.AllFields.DeRham.CompactSupport
import Results.AllFields.NormalCone.Fibre
import Results.AllFields.MultiplicativeGroup.Main
import Results.AllFields.MultiplicativeGroup.KummerClass
import Results.AllFields.MultiplicativeGroup.Supports
import Results.AllFields.NormalCone.Restriction
import Results.AllFields.NormalCone.RemovingDivisor
import Results.AllFields.NormalCone.ReductionToSmooth


namespace MainClauses.ArithmeticGeometry.Mixed

theorem Base.deRham : KisinDeRhamStatement :=
  have f := deformFibre deform
  Mixed.deRham (toSmooth Base.aff embed Base.shift (crossing SchemeModifications.st_chart) deformExists deform
    (step subs Base.hrs Base.etale_triple_long_exact_sequence Base.chg filt Base.rels deform f (restrict subs Base.hrs f gmVan conic)
      (gm subs Base.chg Base.rels (gmLevel subs Base.hrs Base.chg Base.rels) lift Base.all) Base.all) filt Base.towerLimitLaws_holds Base.rels Base.excOver)
    Base.spaces Resolution.normalCrossings SchemeModifications.st_family compact_support_isDeRham Base.all Base.cont Base.unramified

end MainClauses.ArithmeticGeometry.Mixed
