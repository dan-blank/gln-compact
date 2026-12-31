import Mathlib
import AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def PairingAdjointAdditive : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X X' : C.Dv) (B B' : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    IsPointFieldDegreeZeroDivisor k C P X → IsPointFieldDegreeZeroDivisor k C P X' → IsBackwardDifferentialMap k p Δ Δ' P X B → IsBackwardDifferentialMap k p Δ Δ' P X' B' →
    IsBackwardDifferentialMap k p Δ Δ' P (X + X') (B + B') ∧ (C.fl X ≤ k0 K k Ω → B = 0)

end PadicSections.G.Mv
