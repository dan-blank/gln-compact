import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Filtration

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od)
open Gens (all)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C ρ κ ε x y r : ℝ}

theorem exists_fin_range {α β : Type} {φ : α → β} {A : Set α} {F : Set β} {N : ℕ} (ne : A.Nonempty) (sub : F ⊆ φ '' A) (card : F.encard ≤ N) :
    ∃ f : Fin N → α, (∀ t, f t ∈ A) ∧ F ⊆ .range fun t => φ (f t) := by
  have := (Set.finite_of_encard_le_coe card).fintype
  have := ne.to_subtype
  obtain ⟨e⟩ : Nonempty (F ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, ← Nat.cast_le (α := ℕ∞), ← Set.toFinset_card, ← Set.encard_eq_coe_toFinset_card])
  choose g m eq using fun x : F => sub x.2
  exact ⟨fun t => (Function.extend e (fun x => (⟨g x, m x⟩ : A)) (Classical.arbitrary _) t).1, fun _ => Subtype.prop _, fun x k =>
    ⟨e ⟨x, k⟩, by simp [e.injective.extend_apply, eq]⟩⟩

variable (𝓒 S) in
def Cells.near (U : Set (Label n)) (δ ε : ℝ) (E : ℝ × ℝ) (l : ℒ) : Gens S.R := (fun f => (E, od (od (ev f)))) '' {f | f ∈ S.sec E ∧ S.Nearly (𝓒.box (𝓒.cell l) U) δ ε f}

end FormsAsCovers.Blur.Diagonal
