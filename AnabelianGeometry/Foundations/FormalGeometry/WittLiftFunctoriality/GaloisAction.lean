import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.GaloisActionStatements
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PowerCongruence

noncomputable section

namespace PadicSections
namespace G

namespace GeoOfGalG

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfGalS

section gen
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

theorem pA : algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) (Ideal.Quotient.mk _ (p : ConstructionWittRing om q)) =
    (p : LevelAdjoinRootRing om q κ Fs Fb) := by simp

end gen

end GeoOfGalG
end G
end PadicSections
