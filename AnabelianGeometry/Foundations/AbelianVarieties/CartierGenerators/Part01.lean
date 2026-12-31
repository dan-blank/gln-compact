import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.ThetaRatioRational
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.ProjectedRelation
import AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open scoped TensorProduct

def CartierPreservesFunctions : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C)
    (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ f ∈ C.FunctionSubfieldOver L, Δ.CartierOperator p f ∈ C.FunctionSubfieldOver L

end PadicSections.G.Mv
