import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.DifferenceCase

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def GenericOverAlgebraicExtension.IsGenericOverClosures {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (P V : C.CurvePlace₂) : Prop :=
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → C.ptF L0 P ≤ L → (∀ a ∈ L, IsAlgebraic (C.ptF L0 P) a) →
    C.IsGenericPointOver L V

end PadicSections.G.Mv
