import Motives.AbelianVarieties.Shtukas.Count.Mean
import Motives.AbelianVarieties.Shtukas.Chart.Entropy
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Real Equiv
variable {X Z Γ Ω Ω' : Type} [AddCommGroup X]

structure Dither (q : Setoid X) (B : ℕ) (η : ℝ) (k : ℕ) (K : ℝ) where
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  v : E → X
  rounding₂ : X → X
  turn : X → Fin B → Perm E
  reading : IsEquipartitionReading₂ q
  bad (x) (b : Fin B) : ({e | v (turn x b e) + b.1 • x ≠ v e + b.1 • rounding₂ x}.ncard : ℝ) ≤ η * Nat.card E
  count : (Set.range rounding₂).ncard ≤ exp K
  ncardClassesLe₂ (y) : (Quotient.mk q '' {z | ∃ a a' e e', q a a' ∧ z = y + (a - a') + (v e - v e')}).ncard ≤ k

attribute [instance] Dither.finite Dither.nonempty

@[simps] def slide (g : Z → X) : Perm (Z × X) where
  toFun x := (x.1, x.2 + g x.1)
  invFun x := (x.1, x.2 - g x.1)
  left_inv _ := by simp
  right_inv _ := by simp

def moved (S : System) (g : Perm Ω) (y : S.Flag Ω) : ℝ := dist (S.move g y) y

variable {N S : System} [Finite Ω] [Nonempty Ω] [Finite X] [Finite Z] [Nonempty Z] [Finite Γ] [Nonempty Γ]

theorem moved_move (e : Ω ≃ Ω') (g : Perm Ω) {g' : Perm Ω'} (h : ∀ x, g' (e x) = e (g x)) (y : S.Flag Ω) :
    moved S g' (S.move e y) = moved S g y := by
  rw [moved, S.move_move, show e.trans g' = g.trans e from Equiv.ext h, ← S.move_move, S.dist_move, moved]

theorem moved_slide_comp (e : Γ ≃ Z) (g : Z → X) (y : S.Flag Γ) (w : S.Flag X) :
    moved S (slide g) (S.oplus (S.move e y) w) = moved S (slide (g ∘ e)) (S.oplus y w) := by
  rw [← moved_move (e.prodCongr (.refl X)) (slide (g ∘ e)) (g' := slide g) fun _ => rfl, S.move_oplus, S.move_refl]

variable {B k : ℕ} {η : ℝ}

variable {α : Type} [Fintype α] {μ : α → ℝ} {Ψ : Rule N S α} {q : α → Setoid X} {K : α → ℝ}

end ShtukaTheory.Count
