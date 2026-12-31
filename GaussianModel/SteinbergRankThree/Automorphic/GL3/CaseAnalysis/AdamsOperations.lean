import GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

noncomputable section

namespace SteinbergRankThree.Full.Cases

open Automorphic Matrix ComplexConjugate Finset
open scoped Kronecker

variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ} {f φ : G → ℂ}

inductive Virtual : (G → ℂ) → Prop
  | char {d : ℕ} {f : G → ℂ} : IsChar d f → Virtual f
  | add {f φ : G → ℂ} : Virtual f → Virtual φ → Virtual fun g => f g + φ g
  | smul {f : G → ℂ} (r : ℝ) : Virtual f → Virtual fun g => r * f g

namespace Virtual

theorem of_eq (h : Virtual f) (e : ∀ g, f g = φ g) : Virtual φ := funext e ▸ h

theorem const (r : ℝ) : Virtual fun _ : G => (r : ℂ) := ((char isChar_one).smul r).of_eq (by simp)

theorem sub (h : Virtual f) (k : Virtual φ) : Virtual fun g => f g - φ g := (h.add (k.smul (-1))).of_eq fun g => by push_cast; ring

theorem star (h : Virtual f) : Virtual fun g => conj (f g) := by
  induction h with
  | char h => exact char h.star
  | add _ _ a b => exact (a.add b).of_eq (by simp)
  | smul r _ a => exact (a.smul r).of_eq (by simp)

theorem mul (h : Virtual f) (k : Virtual φ) : Virtual fun g => f g * φ g := by
  induction h with
  | char h => induction k with
    | char k => exact char (h.mul k)
    | add _ _ a b => exact (a.add b).of_eq fun g => by ring
    | smul r _ a => exact (a.smul r).of_eq fun g => by ring
  | add _ _ a b => exact (a.add b).of_eq fun g => by ring
  | smul r _ a => exact (a.smul r).of_eq fun g => by ring

theorem bounded (h : Virtual f) : ∃ C, ∀ g, ‖f g‖ ≤ C := by
  induction h with
  | char h => exact ⟨_, h.norm_le⟩
  | add _ _ a b => exact ⟨_, fun g => norm_add_le_of_le (a.choose_spec g) (b.choose_spec g)⟩
  | smul r _ a => exact ⟨_, fun g => norm_mul_le_of_le le_rfl (a.choose_spec g)⟩

end Virtual

section

variable (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g⁻¹ = (ρ g)ᴴ)
include c u

theorem isChar_of_inv : IsChar (Fintype.card ι) fun g => (ρ g).trace :=
  isChar_trace ρ c fun g => by rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← u, ← map_mul, mul_inv_cancel, map_one]

end

theorem exists_rep (h : IsChar d f) : ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ, Continuous ρ ∧ (∀ g, ρ g⁻¹ = (ρ g)ᴴ) ∧ ∀ g, (ρ g).trace = f g :=
  h.imp fun ρ h => ⟨h.1, fun g => (left_inv_eq_right_inv (h.2.1 g).1 (by simp [← map_mul])).symm, h.2.2⟩

@[simps] def kron {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ) : G →* Matrix (ι × κ) (ι × κ) ℂ :=
  ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩

end SteinbergRankThree.Full.Cases
