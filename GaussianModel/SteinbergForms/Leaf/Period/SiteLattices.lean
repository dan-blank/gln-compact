import GaussianModel.SteinbergForms.Leaf.Period.MooreDeterminant
import GaussianModel.SteinbergForms.Leaf.Period.BoundedPoints

noncomputable section
namespace SteinbergForms.Leaf.Shtuka
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n] {z : Shtuka K n} {t μ η : ℝ}

variable (z) in
def incidence (j : ℕ) : K := ∑ i, z.period i ^ ℓ ^ j * z.dual i

variable (K n) in
def tube (j : ℕ) : Set (Shtuka K n) :=
  {z | log z.base ≠ 0 ∧ |Real.logb ℓ z.base.size - j| ≤ 2 / 3 ∧ (ℓ : ℝ)⁻¹ ^ (ℓ : ℝ)⁻¹ ≤ ‖z.incidence j‖}

variable (z) in
def lattice (j : ℕ) : Set (Fin n → ℚ_[ℓ]) := {s | ‖z.site s‖ ^ 2 ≤ max ‖(unity : Roots ℂ_[ℓ])‖ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j • z.base‖}

@[simp] theorem incidence_sl_smul (γ : SL(n, ℚ_[ℓ])) (j) : (γ • z).incidence j = z.incidence j := by simp [incidence, dual_sl_smul]
@[simp] theorem sl_smul_mem_tube (γ : SL(n, ℚ_[ℓ])) (j) : γ • z ∈ tube K n j ↔ z ∈ tube K n j := by simp [tube]
def roots (z : Shtuka K n) (s : Fin n → ℚ_[ℓ]) (j : Fin n) : Tilted := (Roots.up (z.site s j)).root
structure Transverse (z : Shtuka K n) (μ η : ℝ) : Prop where
  pos : 0 < η
  small : 50 * η ≤ μ
  first : μ ≤ 1 ∧ 2 ≤ η * ℓ
  second : μ ≤ z.base.size ∧ 2 * z.base.size ≤ η * ℓ
  out : ∃ (π : Fin n → Tilted) (Q : _), (∀ i, untilt (π i) = toC (z.period i)) ∧ z.IsDual Q ∧ pw η ≤ z.base.leg (∑ i, teich (π i) * Q i)

end SteinbergForms.Leaf.Shtuka
