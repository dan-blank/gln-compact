import GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

noncomputable section

namespace SteinbergRankThree.Full.Cases

open Automorphic Matrix ComplexConjugate Finset
open scoped Kronecker

variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ} {f φ : G → ℂ}

@[simps] def kron {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ) : G →* Matrix (ι × κ) (ι × κ) ℂ :=
  ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩

end SteinbergRankThree.Full.Cases
