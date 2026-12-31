import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def ConstantOfGenericSimplePoles : Prop := ∀ (K F : Type u) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (f : K[X])
  (g : ℕ) (C : KCurve K F f), KSmooth f g → ∀ (a b : Fin g → K) (R : Fin g → PadicSections.B.HPlace K F),
    (∀ i, C.IsFirstChartPoint (R i) (a i) (b i)) → (∀ i, b i ≠ 0) → Function.Injective a → ∀ h : F,
      PadicSections.B.InL (∑ i, Finsupp.single (R i) 1) h → h ∈ Set.range (algebraMap K F)

end K
end PadicSections

end
