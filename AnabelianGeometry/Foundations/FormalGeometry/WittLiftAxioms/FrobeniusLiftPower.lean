import Mathlib
import AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxSiHb

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

theorem alg_eq {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (a : WittLevelRing om q κ) :
    AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C a)) =
      algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) a := rfl

end GeoOfAxSiHb
end G
end PadicSections
