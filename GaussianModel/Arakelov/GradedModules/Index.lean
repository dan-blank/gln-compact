import GaussianModel.Arakelov.GradedModules.MultiplierProduct
import GaussianModel.Arakelov.GradedModules.Statement

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open Theta (Ends IsLinear)
open GaussianVarieties (Qbar)
open QuaternionForms (Gauge)
open scoped ENNReal NNReal

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r : ℕ} (x : 𝒜.Axes r) (p h t : ℤ) (m : ℕ) {S : 𝒜.Mod Λ} (T : 𝒜.Mod Λ) {a : G}

variable {x p h t m T} (φ : S.Hom T)

variable {μ : Gauge Λ} {𝒦 : Set (𝒜.Mod Λ)} {w : ℕ}

theorem twist_mem (k : Stable 𝒦) (h : T ∈ x.torsion μ 𝒦 (w + r)) (i : Fin (r + 1)) : T.twist (i.1 • x.unit) ∈ x.torsion μ 𝒦 w :=
  have up (a) (m : a ∈ x.ball w) : i.1 • x.unit + a ∈ x.ball (w + r) := move m i (by module)
  ⟨k.twist _ h.1, h.2.1.twist up, fun a m => h.2.2 _ (up a m)⟩

theorem sum_twists (c : G →₀ ℝ) (κ : Fin (r + 1) → ℝ) :
    ∑ a ∈ c.support, c a * ∑ i, κ i * T.len μ (a + i.1 • x.unit) = ∑ i, κ i * (T.twist (i.1 • x.unit)).count μ c 0 := by
  simp only [count, Finsupp.sum, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [mul_left_comm, zero_add, add_comm]; rfl)

theorem enorm_sum_mul {ι : Type} {s : Finset ι} {κ f : ι → ℝ} {ε} (h : ∀ i ∈ s, ‖f i‖ₑ ≤ ε) : ‖∑ i ∈ s, κ i * f i‖ₑ ≤ (∑ i ∈ s, ‖κ i‖₊ : ℝ≥0) * ε := by
  rw [ENNReal.ofNNReal_finsetSum, sum_mul]
  exact (enorm_sum_le ..).trans (sum_le_sum fun i m => (enorm_mul ..).trans_le (mul_le_mul_right (h i m) _))

theorem iSup_le_sum {f : G → ℝ≥0∞} {n : ℕ} : ⨆ b ∈ x.near n {a}, f b ≤ ∑ j ∈ Icc (-n : ℤ) n, f (a + j • x.unit) :=
  iSup₂_le <| by rintro _ ⟨b, rfl, j, k, rfl⟩; exact single_le_sum (f := fun j : ℤ => f (b + j • x.unit)) (by simp) (mem_Icc.2 (abs_le.1 k))

end

variable {R : Type} [Ring R] [Algebra Qbar R] (r w : ℕ)

variable (R) [Theta.Multipliers R]

end Arakelov.Layers.Inner
