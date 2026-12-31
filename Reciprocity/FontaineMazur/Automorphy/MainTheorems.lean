import Reciprocity.FontaineMazur.Automorphy.Conditional.Main
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.BadPrimes
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Reciprocity.FontaineMazur.Character.Main
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Main
import Reciprocity.FontaineMazur.Automorphy.Parameters.Defs
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Statement
import Reciprocity.FontaineMazur.Local.Parameters.StatementWeights
import Reciprocity.FontaineMazur.Automorphy.Parameters.Main
import Reciprocity.FontaineMazur.Comparison.DeRham.Examples
import Reciprocity.FontaineMazur.DeRham.Main
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Main
import Reciprocity.FontaineMazur.Local.HodgeTate.Main

namespace FontaineMazurTheory

open Automorphy Automorphy.Parameters

theorem hasseWeilWithTrueFactors [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] : HasseWeilWithTrueFactors :=
  hasseWeilWithTrueFactors_of isLocalLanglands

end FontaineMazurTheory
