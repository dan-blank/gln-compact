import Reciprocity.FontaineMazur.Automorphy.Conditional.Main
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.Main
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
