import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] {W W' : ValuationSubring E} {a b : E} {c d : k}
def hasValueAt₂ (W : ValuationSubring E) (a : E) (c : k) : Prop := W.valuation (a - algebraMap k E c) < 1
theorem valuation_mul_lt_one_of_lt_one_of_mem₂ (h : W.valuation a < 1) (m : b ∈ W) : W.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h ((W.valuation_le_one_iff _).2 m)
theorem mem_of_valuation_lt_one (h : W.valuation a < 1) : a ∈ W := (W.valuation_le_one_iff _).1 h.le
theorem algebraMap_mem_of_place (w : IsPlaceTrivialOnConstants k W) (c : k) : algebraMap k E c ∈ W := w.2 _ (isAlgebraic_algebraMap c)
theorem hasValueAt_add (h : hasValueAt₂ W a c) (g : hasValueAt₂ W b d) : hasValueAt₂ W (a + b) (c + d) := by
  rw [hasValueAt₂, map_add, add_sub_add_comm]; exact W.valuation.map_add_lt h g
theorem hasValueAt_neg (h : hasValueAt₂ W a c) : hasValueAt₂ W (-a) (-c) := by
  rwa [hasValueAt₂, map_neg, neg_sub_neg, ← W.valuation.map_neg, neg_sub]
section
variable (w : ∀ c, algebraMap k E c ∈ W)
include w
theorem mem_of_hasValueAt₂ (h : hasValueAt₂ W a c) : a ∈ W := by simpa using add_mem (mem_of_valuation_lt_one h) (w c)
theorem hasValueAt_mul (h : hasValueAt₂ W a c) (g : hasValueAt₂ W b d) : hasValueAt₂ W (a * b) (c * d) := by
  rw [hasValueAt₂, show a * b - algebraMap k E (c * d) = (a - algebraMap k E c) * b + (b - algebraMap k E d) * algebraMap k E c by rw [map_mul]; ring]
  exact W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem₂ h (mem_of_hasValueAt₂ w g)) (valuation_mul_lt_one_of_lt_one_of_mem₂ g (w c))
theorem valuation_lt_one_iff_value_eq_zero (h : hasValueAt₂ W a c) : W.valuation a < 1 ↔ c = 0 := by
  refine ⟨fun l => ?_, by rintro rfl; simpa [hasValueAt₂] using h⟩
  have := W.valuation.map_sub_lt l h
  rw [sub_sub_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at this
  exact this.resolve_right (· (w _))
end
def valueAgreementSubring (w : IsPlaceTrivialOnConstants k W) (w' : IsPlaceTrivialOnConstants k W') (σ : k ≃+* k) : Subring E where
  carrier := {a | ∃ c, hasValueAt₂ W a c ∧ hasValueAt₂ W' a (σ c)}
  mul_mem' := fun ⟨c, u, v⟩ ⟨d, x, y⟩ => ⟨c * d, hasValueAt_mul (algebraMap_mem_of_place w) u x, map_mul σ c d ▸ hasValueAt_mul (algebraMap_mem_of_place w') v y⟩
  one_mem' := ⟨1, by simp [hasValueAt₂], by simp [hasValueAt₂]⟩
  add_mem' := fun ⟨c, u, v⟩ ⟨d, x, y⟩ => ⟨c + d, hasValueAt_add u x, map_add σ c d ▸ hasValueAt_add v y⟩
  zero_mem' := ⟨0, by simp [hasValueAt₂], by simp [hasValueAt₂]⟩
  neg_mem' := fun ⟨c, u, v⟩ => ⟨-c, hasValueAt_neg u, map_neg σ c ▸ hasValueAt_neg v⟩
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c)
include hk
end ProPGrothendieck.CurveTowers.A.H
