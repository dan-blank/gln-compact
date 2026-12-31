import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.LiftedGaloisAction.ReductionOfFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace ActExE

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K]
  {om : TeichmullerMapData k p} {q κ : ℕ} {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
  {rd : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* K} {y th : K}

def tt (hex : ∀ de : K ≃ₐ[IntermediateField.adjoin k {y}] K,
    ∃ t, aeval t (LevelPolynomialLift om q (κ + 1) Fs Fb) = 0 ∧ rd t = de th)
    (de : K ≃ₐ[IntermediateField.adjoin k {y}] K) : LevelAdjoinRootRing om q (κ + 1) Fs Fb :=
  Classical.choose (hex de)

end ActExE
end G
end PadicSections
