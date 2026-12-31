import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module Submodule RealInnerProductSpace Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
abbrev HilbertSchmidtOperators := PiLp 2 fun _ : Fin (finrank ℝ E) => E

def op : HilbertSchmidtOperators E ≃ₗ[ℝ] E →L[ℝ] E := WithLp.linearEquiv .. ≪≫ₗ (stdOrthonormalBasis ℝ E).toBasis.constr ℝ ≪≫ₗ LinearMap.toContinuousLinearMap

def pr (U : Submodule ℝ E) : HilbertSchmidtOperators E := .toLp 2 fun i => U.starProjection (stdOrthonormalBasis ℝ E i)

@[simp] theorem orthProj_bot : pr (⊥ : Submodule ℝ E) = 0 := by ext; simp [pr]

def projectionForForm (U : Submodule ℝ E) (g : E ≃ₗ[ℝ] E) : HilbertSchmidtOperators E := pr (U.map g.toLinearMap)

@[simp] theorem projectionAt_bot : projectionForForm (⊥ : Submodule ℝ E) = 0 := by ext1; simp [projectionForForm]

end GaussianFoundations.Moduli.Matrices
