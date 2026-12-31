import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield

noncomputable section

namespace PadicSections
namespace G
namespace KummerClassLinearFactors

open Polynomial

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {j : HE.RatFuncZModClosure p → HE.Cl K} {x : HE.RatFuncZModGaloisGroup p} {g : HE.GK K}

local notation "k1" => HE.kSet (K := RatFunc (ZMod p)) p
local notation "k2" => HE.kSet (K := K) p

end

end KummerClassLinearFactors
end G
end PadicSections
