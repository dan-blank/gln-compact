import GaussianModel.FormsAsCovers.RankModules.AlmostRationalModules

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre)

variable {α β γ : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β] [Lattice γ] [OrderBot γ] [RankLattice γ] {θ : ℝ}

structure Quasi (ℓ : α → β) (θ : ℝ) : Prop where
  le (X Y) : exc (ℓ X) (ℓ Y) ≤ exc X Y + θ
  ge (X Y) : exc X Y ≤ exc (ℓ X) (ℓ Y) + θ
  onto (Z) : ∃ X, dist (ℓ X) Z ≤ θ

theorem excess_le_add_dist₂ (a b c d : α) : exc a b ≤ exc c d + dist a c + dist b d := by
  linarith [excess_triangle₄ a c b, excess_triangle₄ c d b, excess_le_dist₂ a c, excess_le_dist₂ d b, dist_comm b d]

theorem excess_le_excess_add_dist (a b c d : α) : exc a b ≤ exc c d + dist c a + dist d b := by rw [dist_comm c, dist_comm d]; exact excess_le_add_dist₂ ..

namespace Quasi
section
variable {ℓ : α → β} (h : Quasi ℓ θ) (X Y : α)
include h

theorem nonneg : 0 ≤ θ := by simpa using h.le ⊥ ⊥
theorem rank : |rk (ℓ X) - rk X| ≤ 3 * θ := by
  obtain ⟨Z, z⟩ := h.onto ⊥
  have a := excess_le_excess_add_dist (ℓ X) ⊥ (ℓ X) (ℓ Z)
  rw [excess_bot₂, dist_self] at a
  exact abs_le.2 ⟨by linarith [h.ge X ⊥, excess_bot₂ X, excess_le_rk₂ (ℓ X) (ℓ ⊥), h.nonneg], by linarith [h.le X Z, excess_le_rk₂ X Z, h.nonneg]⟩

theorem sup : dist (ℓ (X ⊔ Y)) (ℓ X ⊔ ℓ Y) ≤ 8 * θ := by
  obtain ⟨Z, z⟩ := h.onto (ℓ X ⊔ ℓ Y)
  have a {A} (l : A ≤ X ⊔ Y) (k : ℓ A ≤ ℓ X ⊔ ℓ Y) : exc (ℓ A) (ℓ (X ⊔ Y)) + exc A Z ≤ 3 * θ := by
    linarith [h.le A (X ⊔ Y), h.ge A Z, excess_eq_zero₂.2 l, excess_eq_zero₂.2 k, excess_le_add_dist₂ (ℓ A) (ℓ Z) (ℓ A) (ℓ X ⊔ ℓ Y), dist_self (ℓ A)]
  rw [dist_eq_excess_add_excess]
  linarith [a le_sup_left le_sup_left, a le_sup_right le_sup_right, excess_sup_le₂ X Y Z, excess_sup_le₂ (ℓ X) (ℓ Y) (ℓ (X ⊔ Y)), h.le (X ⊔ Y) Z,
    excess_triangle₄ (ℓ (X ⊔ Y)) (ℓ Z) (ℓ X ⊔ ℓ Y), excess_le_dist₂ (ℓ Z) (ℓ X ⊔ ℓ Y)]

theorem inf : dist (ℓ (X ⊓ Y)) (ℓ X ⊓ ℓ Y) ≤ 8 * θ := by
  obtain ⟨Z, z⟩ := h.onto (ℓ X ⊓ ℓ Y)
  have a {A} (l : X ⊓ Y ≤ A) (k : ℓ X ⊓ ℓ Y ≤ ℓ A) : exc (ℓ (X ⊓ Y)) (ℓ A) + exc Z A ≤ 3 * θ := by
    linarith [h.le (X ⊓ Y) A, h.ge Z A, excess_eq_zero₂.2 l, excess_eq_zero₂.2 k, excess_le_add_dist₂ (ℓ Z) (ℓ A) (ℓ X ⊓ ℓ Y) (ℓ A), dist_self (ℓ A)]
  rw [dist_eq_excess_add_excess]
  linarith [a inf_le_left inf_le_left, a inf_le_right inf_le_right, excess_inf_le₂ Z X Y, excess_inf_le₂ (ℓ (X ⊓ Y)) (ℓ X) (ℓ Y), h.le Z (X ⊓ Y),
    excess_le_excess_add_dist (ℓ X ⊓ ℓ Y) (ℓ (X ⊓ Y)) (ℓ Z) (ℓ (X ⊓ Y)), dist_self (ℓ (X ⊓ Y))]

end

variable {k V : Lin} [Ranked k] [Ranked V] {ℓ : k.Sub Unit → V.Sub Unit} {θ' : ℝ} (h : Quasi ℓ θ) (l : 8 * θ ≤ θ')
include h l

end Quasi
end FormsAsCovers.GenericFibreTheory
