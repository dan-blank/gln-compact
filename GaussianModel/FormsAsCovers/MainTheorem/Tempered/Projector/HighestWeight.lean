import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.Frames
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.NaturalCoefficients

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics
open Capelli hiding Mat word Q
open Datum (Bd)

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {κ : Type} {H : ℝ} {c d e : ℤ} {σ : κ × Datum k H → ℝ} {X : κ × Datum k H → Forms (k + 2)} {u w : Datum k H → Fin (k + 2) → ℂ}
  {v v' : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

theorem up {f : Datum k H → ℂ} {g : Datum k H → ℝ} (h : f =O[⊤] g) : (fun a : κ × Datum k H => f a.2) =O[⊤] fun a => g a.2 := h.comp_tendsto le_top

variable (σ c) in
def rough : Submodule ℂ (κ × Datum k H → Forms (k + 2)) where
  carrier := {X | ∀ d B, Deg d B → (fun a => B (X a) a.2.x ∅) =O[⊤] fun a => a.2.R ^ (c + d) * σ a}
  zero_mem' _ _ _ := (isBigO_zero ..).congr_left (by simp)
  add_mem' x y d B b := ((x d B b).add (y d B b)).congr_left (by simp)
  smul_mem' c _ x d B b := ((x d B b).const_mul_left c).congr_left (by simp)

theorem rough_op {B} (h : X ∈ rough c σ) (b : Deg d B) (l : c + d ≤ e := by omega) : (fun a => B (X a)) ∈ rough e σ :=
  fun j _ a => add_sub_cancel c (e + j) ▸ h _ _ (a.mul b)

theorem rough_smul {f : Datum k H → ℂ} (h : X ∈ rough c σ) (b : f =O[⊤] (·.R ^ d)) : (fun a => f a.2 • X a) ∈ rough (c + d) σ := fun j B g =>
  ((up b).mul (h j B g)).congr (by simp) fun a => by simp only [zpow_add₀ a.2.R_pos.ne']; ring

theorem rough_mul {f : Datum k H → ℂ} (h : X ∈ rough c σ) (b : f =O[⊤] fun _ => (1 : ℝ)) : (fun a => f a.2 • X a) ∈ rough c σ := add_zero c ▸ rough_smul h b

variable (c σ v) in
def Value : Prop := ∃ X ∈ rough c σ, ∀ a, X a a.2.x = v a

namespace Value

theorem add (h : Value c σ v) (j : Value c σ v') : Value c σ fun a => v a + v' a :=
  let ⟨_, x, e⟩ := h; let ⟨_, y, f⟩ := j; ⟨_, add_mem x y, fun a => congr($(e a) + $(f a))⟩

theorem smul {f : Datum k H → ℂ} (h : Value c σ v) (b : f =O[⊤] (·.R ^ d)) : Value (c + d) σ fun a => f a.2 • v a :=
  let ⟨_, x, e⟩ := h; ⟨_, rough_smul x b, fun a => congr(f a.2 • $(e a))⟩

theorem of {U : Type} [AddCommGroup U] [Module ℂ U] {L : Act (k + 2) U} {F} (h : X ∈ rough c σ) (g : ActsWithDegree L d F) :
    Value (c + d) σ fun a => L.run false (X a) a.2.x (F a.2.x) := let ⟨_, b, e⟩ := g false; ⟨_, rough_op h b le_rfl, fun a => e _ _ a.2.nat.mem⟩

theorem span (Φ : κ × Datum k H → (Fin (k + 2) → ℂ) → _) (s : Fin (k + 2) → Datum k H → _) (lin : ∀ a, IsLinearMap ℂ (Φ a))
    (h : ∀ i, Value c σ fun a => Φ a (s i a.2)) (b : Bd w) (e : ∀ a, w a = ∑ i, w a i • s i a) : Value c σ fun a => Φ a (w a.2) := by
  choose X x f using h
  refine ⟨_, sum_mem (t := univ) fun i _ => rough_mul (x i) (b i), fun a => ?_⟩
  conv_rhs => beta_reduce; rw [e, ← IsLinearMap.mk'_apply (lin a), map_sum]
  simp [f, (lin a).2]

end Value

def Across (w : Datum k H → Fin (k + 2) → ℂ) : Prop := Bd w ∧ ∀ a, w a ⬝ᵥ a.x.2.1 = 0

variable (h : X ∈ rough 0 σ)
include h

end FormsAsCovers.Summit.Tempered.Leaf
