import GaussianModel.Foundations.Laurent.Clifford.LocalEstimates

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie TensorProduct
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Kronecker
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]
  {m : Type} [Fintype m] [DecidableEq m] {σ : G →* Matrix m m ℂ}

variable (σ) in
noncomputable def act : Alg G ⊗[ℝ] Alg G →ₗ[ℝ] Matrix m m ℂ := lift ((LinearMap.mul ℝ _).compl₁₂ (diff σ).toLinearMap (diff σ).toLinearMap)

@[simp] theorem act_tmul (X Y : Alg G) : act σ (X ⊗ₜ Y) = diff σ X * diff σ Y := rfl

variable {T : Alg G ⊗[ℝ] Alg G} (h : ∀ ρ : Irrep G, act ρ.hom T = 0)
include h

end GaussianFoundations.Laurent.Clifford
