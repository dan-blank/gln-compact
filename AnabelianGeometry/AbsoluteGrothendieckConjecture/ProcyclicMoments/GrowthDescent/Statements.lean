import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def IsNotEigenvector (φ : MulAut F) (V : Subgroup F) (z : F) : Prop :=
  ¬ ∃ (j : ℕ) (u : ℤ_[p]), Keeps (φ ^ p ^ j : MulAut F) V ∧
    ∀ lam, IsHom p V lam → lam ((φ ^ p ^ j : MulAut F) z) = u * lam z

def HasGrowthOrderAt (Q : Dist p F) (i : ℕ) (V : Subgroup F) (z : F) : Prop :=
  ∃ (n₀ : ℕ) (C : ℝ), ∀ k ≥ n₀, ∀ z' : F, z⁻¹ * z' ∈ NN p n₀ V → ∀ f,
    IsInd p f {x | z'⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ C * (p : ℝ) ^ (i * k)

def VanAt (Q : Dist p F) (V : Subgroup F) (z : F) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z' : F, z⁻¹ * z' ∈ NN p n₀ V → ∀ f : LocallyConstant F ℂ_[p],
    IsInd p f {x | z'⁻¹ * x ∈ NN p n V} → Q f = 0

end Group

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
