import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.LabelledRing

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open Gens (all)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ ι : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C ρ κ ε : ℝ} {N₀ : ℕ}

theorem Square.move_mem' (J) {D} {s : S.R} (h : s ∈ S.sec D) : QuaternionForms.move J s ∈ S.sec D := let ⟨g, e⟩ := QuaternionForms.exists_move_eq J s; e ▸ S.copy_mem g h

structure IsColouring {T : Type} [TopologicalSpace T] (E : Set T) (V : ι → Set T) (colour : ι → Fin N₀) : Prop where
  isOpen (i : ι) : IsOpen (V i)
  cover : E ⊆ ⋃ i, V i
  disjoint {i j : ι} : colour i = colour j → i ≠ j → Disjoint (V i) (V j)

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

theorem isLocal_at {D} {F : Set S.R} (m : F ⊆ S.sec D) (h : ∀ y, ∀ c ∈ a.levels.cell ⊥, F.MapsTo (a.act (onSide y c)) F) : a.levels.IsLocal fun _ => .at D F :=
  ⟨fun _ => Set.image_subset_iff.2 m, monotone_const, by rintro y l c k _ ⟨_, ⟨f, x, rfl⟩, rfl⟩; exact ⟨_, h y c (𝓒.anti bot_le k) x, rfl⟩⟩

end Cells.Action
end FormsAsCovers.Blur.Diagonal
