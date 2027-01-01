import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def LinearFactorProduct₃ (y : K) (Fs : Finset k) : K := y * ∏ a ∈ Fs, (y - algebraMap k K a)

def IsMonogenicModelData (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) (th : K) :
    Prop :=
  Transcendental k y ∧ (0 : k) ∉ Fs ∧ IntermediateField.adjoin k {y, th} = ⊤ ∧
  ∃ Fb : Polynomial (Polynomial k), Fb.Monic ∧
    Fb.natDegree = Module.finrank (IntermediateField.adjoin k {y}) K ∧
    (Fb.map (Polynomial.aeval y).toRingHom).eval th = 0 ∧
    ∃ u ∈ Algebra.adjoin k {y, (LinearFactorProduct₃ y Fs)⁻¹, th},
      u * (Fb.derivative.map (Polynomial.aeval y).toRingHom).eval th = 1

def NonUnitPlacesOfTranslates (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (y : K) (Fs : Finset k) :
    Set (ValuationSubring K) :=
  {v | v ∈ PlacesOverSubfield (K := K) k ∧ (v.valuation y ≠ 1 ∨ ∃ a ∈ Fs, v.valuation (y - algebraMap k K a) ≠ 1)}

end KummerReductionSourceData
end G
end PadicSections
