import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.BlockMatching

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon.Points

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand Grand.Transport Finset
open Grand.Variety (Consts excess IsGeneric Ray)
open scoped Polynomial Pointwise

attribute [local irreducible] spread

variable {K F β : Type} [OpField K] [OpField F] [Consts K F] [Fintype β] {N W U : Set F} {n m z D D' R e : ℕ} {μ δ ε θ η : ℝ} (P : Points K F)

theorem sum_nonneg_of_card {α : Type} {f : α → ℝ} {b : ℕ} (p : 0 < b) (h : ∀ B : Finset α, #B = b → 0 ≤ ∑ a ∈ B, f a) (l : b ≤ n) :
    ∀ B : Finset α, #B = n → 0 ≤ ∑ a ∈ B, f a := by
  classical
  induction n, l using Nat.le_induction with
  | base => exact h
  | succ n l ih =>
    intro B e
    obtain ⟨A, sub, c⟩ := exists_subset_card_eq (s := B) (n := n) (by omega)
    obtain ⟨a, m, k⟩ := exists_le_of_sum_le (f := fun _ => 0) (g := f) (s := A) (card_pos.1 (by omega)) (by simpa using ih A c)
    rw [← add_sum_erase _ _ (sub m)]; exact add_nonneg k (ih _ (by simp [sub m, e]))

def Dense {L : Lin} [Tensor L] {α : Type} [Fintype α] (θ ζ : ℝ) (C : L.Sub (Fin n × α)) : Prop := ∃ (b : ℕ) (Γ : Finset α), 0 < b ∧ b ≤ n ∧ Γ.Nonempty ∧
  ∀ B : Finset (Fin n), #B = b → θ * b * #Γ + ζ ≤ rk (C.map (.pull (Subtype.val : (B ×ˢ Γ : Finset _) → _)))

section
variable {L : Lin} [Tensor L] {α : Type} [Fintype α] {ζ : ℝ} {C C' : L.Sub (Fin n × α)}

theorem Dense.mono (h : Dense θ ζ C) (l : C ≤ C') : Dense θ ζ C' :=
  let ⟨b, Γ, p, q, r, h⟩ := h; ⟨b, Γ, p, q, r, fun B e => (h B e).trans (rk_mono (Lin.Sub.map_mono _ l))⟩

theorem Dense.exists_line (h : Dense θ ζ C) {f : Fin n × α → ℝ} (k : ∀ B : Finset _, rk (C.map (.pull (Subtype.val : B → _))) ≤ ∑ v ∈ B, f v + ζ) :
    ∃ y, θ * n ≤ ∑ v, f (v, y) := by
  obtain ⟨b, Γ, p, q, r, h⟩ := h
  have := sum_nonneg_of_card (f := fun v => ∑ y ∈ Γ, f (v, y) - θ * #Γ) p (fun B e => by
    have := (h B e).trans (k _)
    rw [sum_product] at this
    rw [sum_sub_distrib, sum_const, e, nsmul_eq_mul]; linarith) q univ (by simp)
  rw [sum_sub_distrib, sum_comm] at this
  exact (exists_le_of_sum_le r (f := fun _ => θ * n) (g := fun y => ∑ v, f (v, y)) (by simp at this ⊢; linarith)).imp fun _ => And.right
end

variable {P} {d : β → F[X]} {Z Z' R' : ℕ}

theorem Comb.mono {x y} (h : P.Comb W x y) (l : W ⊆ U) : P.Comb U x y := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | term a m => exact .term a (l m)

end FormsAsCovers.Sheaf.Pigeon.Points
