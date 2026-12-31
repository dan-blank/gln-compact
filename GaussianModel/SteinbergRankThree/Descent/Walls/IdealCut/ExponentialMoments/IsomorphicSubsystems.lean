import GaussianModel.MaassForms.Variety.Hull.Main
import GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section
namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Lin.Sub

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A B C R K Q Q' N' A' N₁ A₁ : Ω.Sub Unit} {c δ ε κ b : ℝ}

variable (k) in
def Link (N A R B : Ω.Sub Unit) (c δ : ℝ) : Prop := ∃ (C : _) (f : Ω.Map Unit Unit), k C ∧ k.HasMap f ∧ C ≤ N ∧ C ≤ f.preimage R ∧
  Disjoint C f.ker ∧ c ≤ rk C ∧ dist (C ⊓ A) (C ⊓ f.preimage B) ≤ δ

variable [Complete Ω] (rich : k.Rich)
include rich

end SteinbergRankThree.Descent.Walls
