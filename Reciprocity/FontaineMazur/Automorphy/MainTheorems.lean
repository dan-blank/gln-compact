import Reciprocity.FontaineMazur.Automorphy.Conditional.Main
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.BadPrimes
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Reciprocity.FontaineMazur.Character.Main
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Main
import Reciprocity.FontaineMazur.Automorphy.Parameters.Main
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Main
import Reciprocity.FontaineMazur.Local.HodgeTate.Main
import Reciprocity.FontaineMazur.Comparison.DeRham.Examples

namespace FontaineMazurTheory

open Automorphy Automorphy.Parameters

theorem hasseWeilWithTrueFactors [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] : HasseWeilWithTrueFactors :=
  hasseWeilWithTrueFactors_of isLocalLanglands

end FontaineMazurTheory
