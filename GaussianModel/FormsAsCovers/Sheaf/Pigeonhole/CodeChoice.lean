import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.BlockMatching

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon.Points

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand Grand.Transport Finset
open Grand.Variety (Consts excess IsGeneric Ray)
open scoped Polynomial Pointwise

attribute [local irreducible] spread

variable {K F β : Type} [OpField K] [OpField F] [Consts K F] [Fintype β] {N W U : Set F} {n m z D D' R e : ℕ} {μ δ ε θ η : ℝ} (P : Points K F)

def Dense {L : Lin} [Tensor L] {α : Type} [Fintype α] (θ ζ : ℝ) (C : L.Sub (Fin n × α)) : Prop := ∃ (b : ℕ) (Γ : Finset α), 0 < b ∧ b ≤ n ∧ Γ.Nonempty ∧
  ∀ B : Finset (Fin n), #B = b → θ * b * #Γ + ζ ≤ rk (C.map (.pull (Subtype.val : (B ×ˢ Γ : Finset _) → _)))

section
variable {L : Lin} [Tensor L] {α : Type} [Fintype α] {ζ : ℝ} {C C' : L.Sub (Fin n × α)}

theorem Dense.mono (h : Dense θ ζ C) (l : C ≤ C') : Dense θ ζ C' :=
  let ⟨b, Γ, p, q, r, h⟩ := h; ⟨b, Γ, p, q, r, fun B e => (h B e).trans (rk_mono (Lin.Sub.map_mono _ l))⟩

end

variable {P} {d : β → F[X]} {Z Z' R' : ℕ}

theorem Comb.mono {x y} (h : P.Comb W x y) (l : W ⊆ U) : P.Comb U x y := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | term a m => exact .term a (l m)

end FormsAsCovers.Sheaf.Pigeon.Points
