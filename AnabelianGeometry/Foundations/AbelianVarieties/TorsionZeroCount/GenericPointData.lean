import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.TorsionToValuationRings

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GenericPointData

def GenericPointJacobianSetup (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (P : C.CurvePlace₂) (τ : Ω) (z : T.M)
    (E₁ : IntermediateField k Ω) : Prop :=
  C.IsJacobianData (k0 K k Ω) T Φ d η i ∧ C.IsGenericPointOver (k0 K k Ω) P ∧ (i z : C.Dv) = C.pnt P - C.pnt C.inf ∧
    E₁ = IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) ∧
    Transcendental k τ ∧ B.IsFunField k E₁ ∧ τ ∈ E₁ ∧ (∀ a ∈ T.fl z, a ∈ E₁) ∧ ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ z

end GenericPointData

end PadicSections.G.Mv
