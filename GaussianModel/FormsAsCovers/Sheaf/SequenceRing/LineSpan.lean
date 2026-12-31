import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.BoundedGeneration
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.PolynomialModule

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Polynomial
open Grand.Toric (seg)
open scoped ENNReal

variable {K E κ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype κ] {d J Z n : ℕ} {Y : Variety K E d} {D h : Val E → ℝ} {ε : ℚ} {ψ : E}

theorem smul_mem_Γ {s ξ W W'} (m : s ∈ Y.𝒜 D) (k : ξ ∈ Y.Γ W) (l : ∀ G, D G + W G ≤ W' G) : s • ξ ∈ Y.Γ W' := Y.Γ_mono l (m W ξ k)
theorem mul_mem_𝒜 {s t W W'} (m : s ∈ Y.𝒜 D) (k : t ∈ Y.𝒜 W) (l : ∀ G, D G + W G ≤ W' G) : s * t ∈ Y.𝒜 W' := Y.𝒜_mono l (Y.mul_mem m k)

variable (Y h J) in
abbrev box (n : ℕ) := polys (n * J) (Y.Γ ((n : ℝ) • h))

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

abbrev wide (_ : Line κ J Z Y h ε) (n : ℕ) := polys (n * J + ⌊(ε * J : ℝ)⌋₊) (Y.Γ (((n + ε : ℚ) : ℝ) • h))

theorem mul_mem (b) {v} (m : v ∈ box J Y h n) : S.mul b v ∈ S.wide n :=
  times_mem m (by simpa using S.deg b) fun j _ k => smul_mem_Γ (S.mem b j) k fun G => by simp; linarith

include S in
theorem floor_le : ⌊(ε * J : ℝ)⌋₊ ≤ J := Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) (mod_cast S.le_one))

include S in
theorem size_le {c : ℝ} (z : 0 ≤ c) :
    (n * J + ⌊(ε * J : ℝ)⌋₊ : ℕ) * ENNReal.ofReal (Y.vol (((n + ε : ℚ) : ℝ) • h) * c) ≤ .ofReal (c * (n + ε) ^ (d + 1) * (J * Y.vol h)) := by
  have := S.pos; have := vol_nonneg Y h
  rw [vol_smul Y S.polytope (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  grw [Nat.floor_le (by positivity)]; exact le_of_eq (by congr 1; ring)

abbrev _root_.FormsAsCovers.Sheaf.Ring.values (θ : Bool → Y.Lim) : (Bool → ℕ →₀ Y.Amb) →ₗ[(Values K)ᵐᵒᵖ] Bool → Y.Amb := .pi fun b => value _ _ (θ b) ∘ₗ .proj b

def graph (n : ℕ) : Submodule (Values K)ᵐᵒᵖ (Bool → ℕ →₀ Y.Amb) := .pi .univ (fun _ => box J Y h n) ⊓
  ⨅ z : ℕ, (LinearMap.pi fun b => row fun i => (S.D b i).eval (z : Y.Lim) * (S.σ b).eval (z : Y.Lim)).range.comap (values fun _ => (z : Y.Lim))

variable [Algebra ℚ K]

end Line

end FormsAsCovers.Sheaf.Ring
