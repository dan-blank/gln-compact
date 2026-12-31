import GaussianModel.FormsAsCovers.Boundary.LowerBound.PrimeTwo

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Finset Filter Topology
open Tube (Stays duration)
open scoped Matrix
variable {n : ℕ} {c c' : Chain n} {s a ρ : ℝ} {x : Fin n → 𝔸} {i : Fin n}

structure Mates (n : ℕ) where
  σ : Fin n → Fin n
  inv (i : Fin n) : σ (σ i) = i
  near (i : Fin n) : (σ i).1 ≤ i + 1
  kind : (∀ i, σ i = i) ∨ ∀ i, σ i ≠ i

namespace Mates
variable (M : Mates n) {g : GL (Fin n) ℝ}

def turn : Matrix (Fin n) (Fin n) 𝔸 := .of fun j => Pi.single (M.σ j) (j - M.σ j : ℤ)

theorem turn_mulVec (x j) : (M.turn *ᵥ x) j = (j - M.σ j : ℤ) * x (M.σ j) := single_dotProduct ..

def conj (g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) 𝔸 := (up g⁻¹).1 * M.turn * (up g).1

def Near (g : GL (Fin n) ℝ) : Prop := ∀ x : Fin n → 𝔸, (∀ j, |(x j).1| ≤ 1) → ∀ j, |((M.conj g *ᵥ x) j).1 - (j - M.σ j : ℤ) * (x (M.σ j)).1| < 4⁻¹

def Stable (c : Chain n) : Prop := ∀ ⦃s x⦄, x ∈ c.fwd.stab s → M.turn *ᵥ x ∈ c.fwd.stab s

theorem up_conj : (up g).1 * M.conj g = M.turn * (up g).1 := by rw [conj, map_inv, mul_assoc, Units.mul_inv_cancel_left]

variable {M}

theorem Stable.mem (S : M.Stable c) (m : x ∈ ((up g)⁻¹ • c).fwd.stab s) : M.conj g *ᵥ x ∈ ((up g)⁻¹ • c).fwd.stab s := by
  rw [mem_stab_moved, Matrix.mulVec_mulVec, up_conj, ← Matrix.mulVec_mulVec]; exact S (mem_stab_moved.1 m)

variable (S : M.Stable c) (N : M.Near g) (T : Tri c g)
include S N T

end Mates
end FormsAsCovers.Boundary.Lower
