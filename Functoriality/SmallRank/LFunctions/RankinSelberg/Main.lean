import Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.MaassMeanValue
import Functoriality.SmallRank.LFunctions.GodementJacquet.Main
namespace RankinSelbergTheory.Main
end RankinSelbergTheory.Main
namespace RankinSelbergTheory.Main
theorem gj0 : GodementJacquetGammaFactor := GodementJacquetArchimedean.godementJacquetGammaFactor_holds
theorem h3 : H3 := h3_of gj0
theorem all : JacquetShalikaBound₂ ∧ Part ∧ Ent ∧ GlobalFunctionalEquation₂ ∧ GodementJacquetGammaFactor ∧ Avg ∧ Dens ∧ ArchimedeanComponentProperty ∧ CrudeArchimedeanBound ∧ H0 ∧ H1 ∧ H2 ∧ H3 ∧ LocalFactorsHaveNoPoles₂ ∧ Sha ∧
    AutomorphicRepresentationsGL.CuspidalSupportUniqueness ∧ AutomorphicRepresentationsGL.RankinSelbergBoundedInStrips ∧ AutomorphicRepresentationsGL.JacquetShalikaIsobaricClassification :=
  ⟨js, part, ent, fe, gj0, avg, dens, ms, ms0, h0, h1, h2, h3, localFactorsHaveNoPoles_holds, sha, cuspidal_support_uniqueness, gs, isobaric_strong_multiplicity_one⟩
end RankinSelbergTheory.Main
