import Mathlib
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerClassPolynomials

open Polynomial ConstantSubfieldAlgClosed

section
variable {p : ℕ} [hp : Fact p.Prime] [CharP (HE.Cl (RatFunc (ZMod p))) p]
  {K : Type} [Field K] {j : HE.RatFuncZModClosure p → HE.Cl K} {x : HE.RatFuncZModGaloisGroup p} {g : HE.GK K}

local notation "k1" => HE.kSet (K := RatFunc (ZMod p)) p
local notation "k2" => HE.kSet (K := K) p
local notation "S1" => kSub (F := RatFunc (ZMod p)) p

end

end KummerClassPolynomials

end G
end PadicSections
