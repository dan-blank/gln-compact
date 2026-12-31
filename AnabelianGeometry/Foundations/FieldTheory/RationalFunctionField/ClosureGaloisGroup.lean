import Mathlib
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

abbrev RatFuncZModClosure : Type := Cl (RatFunc (ZMod p))

abbrev RatFuncZModGaloisGroup : Type := GK (RatFunc (ZMod p))

def cX : RatFuncZModClosure p := algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) RatFunc.X

def CDegIs {E : Type} [Field E] (g : GK E) (a : ProfiniteInteger) : Prop :=
  ∀ n : ℕ+, ∀ c ∈ kSet (K := E) p, c ^ (p ^ (n : ℕ)) = c → g c = c ^ (p ^ (a.1 n).val)

end HE
end G
end PadicSections

end
