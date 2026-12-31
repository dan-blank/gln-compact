import Mathlib

open Filter Topology
open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices

section Mat

variable {S : Type} [NormedCommRing S] {I : Type}

def isNullColMatrix (a : I → I → S) : Prop :=
  (∃ C : ℝ, ∀ i j, ‖a i j‖ ≤ C) ∧ ∀ j, Tendsto (fun i => a i j) cofinite (𝓝 0)

noncomputable def tsumMatrixMul (a b : I → I → S) : I → I → S :=
  fun i j => ∑' k, a i k * b k j

open Classical in
noncomputable def infiniteIdentityMatrix : I → I → S :=
  fun i j => if i = j then 1 else 0

noncomputable def matrixSupNorm (a : I → I → S) : ℝ :=
  ⨆ i, ⨆ j, ‖a i j‖

end Mat

def NullColNearOneCocycleCoboundary : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (S : Type) [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
    [MulSemiringAction G S] (I : Type) [Nonempty I] (C₁ ε : ℝ) (U : G → I → I → S),
    (∀ (g : G) (x : S), ‖g • x‖ = ‖x‖) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
      ∃ α : S, (∀ h ∈ H, h • α = α) ∧ ‖α‖ ≤ C₁ ∧
        ∃ Q : Finset G, (∀ g : G, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧ ∑ q ∈ Q, q • α = 1) →
    (∀ σ, isNullColMatrix (U σ)) →
    (∀ σ₀ : G, ∀ δ > 0, ∀ᶠ σ in 𝓝 σ₀, matrixSupNorm (U σ - U σ₀) < δ) →
    (∀ σ τ, U (σ * τ) = tsumMatrixMul (U σ) (fun i j => σ • U τ i j)) →
    (∀ σ, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ ε) →
    0 ≤ ε → C₁ * ε < 1 →
    ∃ B B' : I → I → S, isNullColMatrix B ∧ isNullColMatrix B' ∧
      tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
      matrixSupNorm (B - infiniteIdentityMatrix) ≤ C₁ * ε ∧
      ∀ σ, U σ = tsumMatrixMul B (fun i j => σ • B' i j)

end AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices
