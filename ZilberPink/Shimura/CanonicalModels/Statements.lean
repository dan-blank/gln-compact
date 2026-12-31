import ZilberPink.Shimura.Analysis.Statements
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.CanonicalModels
open Matrix Complex Filter Topology
open SiegelZilberPink (Par)

section
variable (D : LieLatticeDatum)
def IsSpanProjector (e : SquareMatrix₁₁ D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
variable {D}
end
end ShimuraZilberPink.CanonicalModels
