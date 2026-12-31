import GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.LocalGeneration
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.TaylorIdentities
import GaussianModel.SteinbergRankThree.Frames.Forms.Extension.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations Maass RankTwoForms Half Filter Topology Finset Wronskian Extension
open scoped NNReal Pointwise

abbrev Two := Option Unit

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t : ℝ} {y : Hs}

structure Small where
  W : Set G
  V : Set Gt
  Δ : Set (GL (Fin 3) ℚ_[ℓ])
  y : Hs
  mem : y ∈ region Hs 0
  compact : IsCompact W
  W_mem : W ∈ 𝓝 1
  V_mem : V ∈ 𝓝 1
  covered : V ⊆ onLeaf 1 '' W
  distant : Distant Δ
  far {g g' u u' δ} : g ∈ W → g' ∈ W → u ∈ V → u' ∈ V → u' * u⁻¹ = shift g g' δ → δ ≠ 1 → unitMat δ ∈ Δ
  apart {γ : Γ} {g} : g ∈ W → γ • g ∈ W → γ ≠ 1 → ∀ z ∈ region Hs 0, γ • z ∉ region Hs 6

variable {L : Label K (Two → Hs) (Two → Γ) (Two → G)} {F e : L.Fun} {w : Two → ℝ} {j : Cocycle σ (Two → Hs) (Two → Γ)} (S : Small)

end SteinbergRankThree.Lam.Twists
