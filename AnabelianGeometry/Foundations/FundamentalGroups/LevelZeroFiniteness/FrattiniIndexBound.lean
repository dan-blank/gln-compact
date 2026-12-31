import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AbstractFrattiniIndex

def afr (G : Type) [Group G] (l : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => Subgroup.normalClosure ({x | ∃ y ∈ afr G l j, x = y ^ l} ∪
      {x | ∃ a ∈ afr G l j, ∃ c ∈ afr G l j, x = a * c * a⁻¹ * c⁻¹})

instance frattini_series_term_normal (G : Type) [Group G] (l : ℕ) : ∀ j, (afr G l j).Normal
  | 0 => by rw [afr]; infer_instance
  | _ + 1 => by rw [afr]; infer_instance

lemma afr_succ_le_afr (G : Type) [Group G] (l j : ℕ) : afr G l (j + 1) ≤ afr G l j := by
  rw [afr]
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (⟨y, hy, rfl⟩ | ⟨a, ha, c, hc, rfl⟩)
  · exact Subgroup.pow_mem _ hy _
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc) (Subgroup.inv_mem _ ha))
      (Subgroup.inv_mem _ hc)

lemma pow_mem_afr_succ (G : Type) [Group G] (l j : ℕ) {y : G} (hy : y ∈ afr G l j) :
    y ^ l ∈ afr G l (j + 1) := by
  rw [afr]
  exact Subgroup.subset_normalClosure (Or.inl ⟨y, hy, rfl⟩)

lemma commutator_mem_afr_succ (G : Type) [Group G] (l j : ℕ) {a c : G} (ha : a ∈ afr G l j)
    (hc : c ∈ afr G l j) : a * c * a⁻¹ * c⁻¹ ∈ afr G l (j + 1) := by
  rw [afr]
  exact Subgroup.subset_normalClosure (Or.inr ⟨a, ha, c, hc, rfl⟩)

def fb (d l : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => fb d l j * l ^ (fb d l j * d)

end AbstractFrattiniIndex
end G
end PadicSections
