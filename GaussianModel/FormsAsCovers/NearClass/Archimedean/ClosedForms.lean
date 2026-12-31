import GaussianModel.FormsAsCovers.NearClass.Archimedean.LocalToSheaf
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X)

noncomputable section

variable {P κ : Type} [Fintype κ] {Y : Space P} {n : ℕ} {F : Setup Y} (A : Norm.Atlas n F.toFibre) (m : ℕ) (τ W D : P → ℝ) (u : κ → P → ℝ)

def trim (z W D : P → ℝ) (l : ℕ) : P → ℝ := D ⊓ (((2 * l + 4 : ℝ) • z - W) ⊔ 0)

structure Patches (P : Type) where
  (c r : ℕ → ℝ)
  (w e G : ℕ → P → ℝ)
  Θ : ℕ → Poly P

def Patches.cycle (π : Patches P) (D : P → ℝ) (i : ℕ) : Poly P := X (π.w i * (D ⊓ π.e i)) * π.Θ i

def Patches.upto (π : Patches P) (D : P → ℝ) (N : ℕ) : Poly P := ∑ i ∈ range N, π.c i • π.cycle D i

variable (F) in
structure Tidy (π : Patches P) (a : ℕ → ℝ) : Prop where
  div : W ∈ Y.Div
  depth : W ≤ τ
  nonneg : 0 ≤ D
  le : D ≤ W ⊔ 0
  tame : D ∈ F.Tame
  base (k) : u k ∈ F.Tame
  weight (i p) : |π.w i p| ≤ 1
  tube (i) : 0 ≤ π.e i ∧ π.G i ≤ π.e i
  one_le (i) : 1 ≤ π.r i
  r_le (i) : π.r i ≤ a i
  dom (i) : F.Dom (π.r i) (π.w i * (D ⊓ π.e i))
  bounded (i) : Bounded F (π.Θ i) (a i)
  summable : Summable fun i => |π.c i| * (π.r i * a i)

variable {A m τ W D u} {π : Patches P} {a : ℕ → ℝ} {U : Ultrafilter P} {l i : ℕ} {ε : ℝ}

theorem cls_zero {L} {v : P → ℝ} (e : v =ᶠ[L] 0) (h : v ∈ F.Tame) : F.cls L (X v) = 0 := (flat_zero e).cls h

theorem based_of_norm {ζ a b} (p : 0 ≤ a) (h : ‖F.cls (F.near F.z U) ζ‖ ≤ b) : Based F U u ζ a b := ⟨0, fun _ => ⟨zero_mem _, by simpa⟩, by simpa⟩

namespace Tidy
variable (t : Tidy F τ W D u π a)
include t
omit [Fintype κ]

theorem pos (i) : 0 < π.r i := one_pos.trans_le (t.one_le i)
theorem tame_patch (i) : π.w i * (D ⊓ π.e i) ∈ F.Tame := ⟨_, (t.pos i).le, t.dom i⟩
theorem trim_nonneg (l) : 0 ≤ trim F.z W D l := le_inf t.nonneg le_sup_right
theorem bounded_cycle (i) : Bounded F (π.cycle D i) (π.r i * (F.R * fee F) * a i) := (bounded_X (t.dom i) (t.pos i)).mul (t.bounded i)

theorem trim_eq (h : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p) : trim F.z W D l =ᶠ[F.near F.z U] D :=
  ⟨(l + 2 : ℝ) • F.z - W, by have := t.div; have := F.dom.div; divisor, h.mono fun p h => by dsimp; linarith,
    fun p _ _ q => min_eq_left ((t.le p).trans (max_le_max_right _ (by dsimp at q ⊢; linarith)))⟩

end Tidy

end
end FormsAsCovers.Near.Arch
