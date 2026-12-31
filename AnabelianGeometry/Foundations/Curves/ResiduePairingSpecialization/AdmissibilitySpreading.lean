import Mathlib
import AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.RationalPrincipalDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsVanishingRationalFunction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T W : Finset C.CurvePlace₂), (∀ V ∈ T, C.IsRationalPointOver (k0 K k Ω) V) → (∀ V ∈ W, V ∉ T) →
    ∃ t ∈ C.FunctionSubfieldOver (k0 K k Ω), t ≠ 0 ∧ (∀ V ∈ T, V.1.valuation t < 1) ∧ ∀ V ∈ W, t⁻¹ ∈ V.1

end PadicSections.G.Mv
