import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.TaylorFundamentalLemma
import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.NonatomicTerm

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset MeasureTheory Filter Topology Automorphic

variable {F : Type} [Field F] [NumberField F] {L M N ε : ℝ} {μ : Measure (Hecke F)} {𝔪 : Ideal (𝓞 F)} {v : Place F} {c : Place F → ℕ → ℂ}

def twist (c : Place F → ℕ → ℂ) (z : Place F → Circle) (v : Place F) (k : ℕ) : ℂ := c v k * z v ^ k

@[simp] theorem norm_twist (z v k) : ‖twist c z v k‖ = ‖c v k‖ := by simp [twist]

structure Trial (S : Finset (Place F)) (v : Place F) where
  J : ℕ
  n : ℕ
  z : Place F → Circle
  𝔪 : Ideal (𝓞 F)
  μ : Measure (Hecke F)
  one : IsProbabilityMeasure μ
  le : J ≤ n
  orthogonal : Orthogonal 𝔪 μ (J * 2 ^ n)
  prime : ¬v.asIdeal ∣ 𝔪
  coprime : ∀ w ∈ S, ¬w.asIdeal ∣ 𝔪

attribute [instance] Trial.one

end SteinbergRankThree.Analysis.Phase
