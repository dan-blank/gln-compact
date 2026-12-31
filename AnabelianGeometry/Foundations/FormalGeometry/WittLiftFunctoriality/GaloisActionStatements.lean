import Mathlib
import AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfGalS

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

def ReductionOfLiftedPolynomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] (om : TeichmullerMapData k p)
    (q κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (y th : K)
    (rd : LevelAdjoinRootRing om q κ Fs Fb →+* K), rd (yk om q κ Fs Fb) = y → rd (levelAdjoinedRoot om q κ Fs Fb) = th →
    (∀ a : k, rd (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k K a) →
    ∀ P : MvPolynomial (Fin 3) k, rd (hk om q κ Fs Fb P) = MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] P

end GeoOfGalS
end G
end PadicSections
