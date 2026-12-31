import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.RootsOfUnity

namespace PadicSections
namespace V

open B Matrix

section Push

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (p : ℕ)

theorem tateMod_push_apply (s : ConstantPreservingAut₃ K F) (x : TateMod K F p) (n : ℕ) :
    (TateMod.push p s x).1 n = PicardZero.push placeDegreeAutInvariant_holds s (x.1 n) := rfl

end Push

end V
end PadicSections
