import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def ChevalleyExtensionOfPlaces : Prop := ∀ (K L : Type u) [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  (A : Subalgebra K L) (φ : A →ₐ[K] K), ∃ O : ValuationSubring L,
    (∀ a : A, (a : L) ∈ O ∧ O.valuation ((a : L) - algebraMap K L (φ a)) < 1) ∧
    ∀ z ∈ O, ∃ c : K, O.valuation (z - algebraMap K L c) < 1

end K
end PadicSections

end
