import GaussianModel.Foundations.Nullstellensatz.Gates.Groups
import GaussianModel.Foundations.Existence.TracialUltrapower.TraceAlgebra
import GaussianModel.Foundations.Existence.TracialUltrapower.Limit
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PartialTrace

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Set Filter Topology Existence Existence.Model
open scoped ComplexOrder

section
variable {G B N : Type} [Group G] [TracialVonNeumannAlgebra B] [TracialVonNeumannAlgebra N] {H H' : Subgroup G} {φ ψ : G → ℂ} {u : G → B} {v : G → N} {a b : G}

structure IsRep (H : Subgroup G) (φ : G → ℂ) (u : G → B) : Prop where
  one : u 1 = 1
  mul {a b : G} : a ∈ H → b ∈ H → u a * u b = u (a * b)
  star_eq {a : G} : a ∈ H → star (u a) = u a⁻¹
  τ_eq {a : G} : a ∈ H → τ (u a) = φ a

namespace IsRep
variable (h : IsRep H φ u)
include h

theorem mono (l : H' ≤ H) (e : ∀ a ∈ H', φ a = ψ a) : IsRep H' ψ u :=
  ⟨h.one, fun a b => h.mul (l a) (l b), fun a => h.star_eq (l a), fun a => (h.τ_eq (l a)).trans (e _ a)⟩

theorem mem_unitary (m : a ∈ H) : u a ∈ unitary B := by simp [Unitary.mem_iff, h.star_eq, h.mul, h.one, m]

theorem eq (m : a ∈ H) (n : b ∈ H) (o : φ 1 = 1) (e : φ (a⁻¹ * b) = 1) : u a = u b := by
  have p : τ (star (u a) * u b) = 1 := by rw [h.star_eq m, h.mul (inv_mem m) n, h.τ_eq (mul_mem (inv_mem m) n), e]
  have q : τ (star (u b) * u a) = 1 := by simpa [p] using τ_star (star (u a) * u b)
  by_contra z
  simpa [mul_sub, sub_mul, p, q, (h.mem_unitary m).1, (h.mem_unitary n).1, h.one ▸ h.τ_eq H.one_mem, o] using τ_pos (sub_ne_zero.2 z)

end IsRep
end

variable {R N : Type} [Field R] {S T : Set Site}

variable (R) in
abbrev Big := Aut R × Aut ℝ × ℤˣ

variable {a b : Big R} {P : Subgroup (Big R)} {φ : Big R → ℂ} {g : Perm Site}

end GaussianFoundations.Nullstellensatz.Gates
