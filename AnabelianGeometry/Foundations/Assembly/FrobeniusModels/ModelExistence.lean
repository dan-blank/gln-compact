import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Construction

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace

def MDb (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) (th : K)
    (Fb : Polynomial (Polynomial k)) : Prop :=
  Transcendental k y ∧ (0 : k) ∉ Fs ∧ IntermediateField.adjoin k {y, th} = ⊤ ∧
  (Fb.Monic ∧ Fb.natDegree = Module.finrank (IntermediateField.adjoin k {y}) K ∧
    (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0 ∧
    ∃ u ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th},
      u * (Fb.derivative.map (Polynomial.aeval y).toRingHom).eval th = 1)

end WittFunctionFieldModel
end G
end PadicSections
