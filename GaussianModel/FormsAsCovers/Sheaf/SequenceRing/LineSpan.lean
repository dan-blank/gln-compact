import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Flatness
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.PolynomialModule

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Polynomial
open Grand.Toric (seg)
open scoped ENNReal

variable {K E κ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype κ] {d J Z n : ℕ} {Y : Variety K E d} {D h : Val E → ℝ} {ε : ℚ} {ψ : E}

theorem smul_mem_Γ {s ξ W W'} (m : s ∈ Y.𝒜 D) (k : ξ ∈ Y.Γ W) (l : ∀ G, D G + W G ≤ W' G) : s • ξ ∈ Y.Γ W' := Y.Γ_mono l (m W ξ k)
theorem mul_mem_𝒜 {s t W W'} (m : s ∈ Y.𝒜 D) (k : t ∈ Y.𝒜 W) (l : ∀ G, D G + W G ≤ W' G) : s * t ∈ Y.𝒜 W' := Y.𝒜_mono l (Y.mul_mem m k)

variable (Y h J Z ε κ) in
structure Line where
  polytope : IsPolytope h
  nonneg : 0 ≤ h
  pos : 0 ≤ ε
  le_one : ε ≤ 1
  σ : Bool → Y.Lim[X]
  D : Bool → κ → Y.Lim[X]
  deg (b) : (σ b).natDegree ≤ ⌊(ε * J : ℝ)⌋₊
  mem (b j) : (σ b).coeff j ∈ Y.𝒜 ((ε : ℝ) • h)
  onto (b) : ∃ z : ℕ, 1 - ε ≤ ‖(σ b).eval (z : Y.Lim)‖
  rank {z : ℕ} : z < Z * J → Mx.rk (.of fun b i => (D b i).eval (z : Y.Lim) * (σ b).eval (z : Y.Lim)) ≤ 1 + ε

namespace Line

variable (S : Line κ J Z Y h ε)

abbrev mul (b) := times (Values K)ᵐᵒᵖ Y.Amb (S.σ b)

variable [Algebra ℚ K]

end Line

end FormsAsCovers.Sheaf.Ring
