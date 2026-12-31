import GaussianModel.QuaternionForms.Plane.Basic.ScalarsAndSpots
import GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Metric
open scoped ENNReal
variable {E E' : Type} [VField E] [VField E'] {γ α : Type*} [MulAction 𝔖 γ] {w : γ} {s s' t t' C C' : ℝ} {S : Set Site}

section
variable {a b : E} {A B : Set E} {κ κ' : ℝ}

theorem Tail.nonneg (h : Tail C κ a) : 0 ≤ C := by simpa using (rks_nonneg ..).trans (h 0 le_rfl)
theorem Tail.mono (h : Tail C κ a) (l : C ≤ C') (k : κ' ≤ κ) : Tail C' κ' a := fun s p => (h s p).trans (by have := h.nonneg.trans l; gcongr)

theorem Tail.add (h : Tail C κ a) (k : Tail C' κ b) : Tail (C + C') κ (a + b) := fun s p => by grw [rks_add_le, h s p, k s p, add_mul]
theorem Tail.mul (h : Tail C κ a) (k : Tail C' κ b) : Tail (C + C') (κ / 2) (a * b) := fun s p => by
  grw [show -s = -(s / 2) + -(s / 2) by ring, rks_mul_le, h _ (by positivity), k _ (by positivity)]; ring_nf; rfl

theorem Tail.sum {F : Finset α} {a : α → E} (h : ∀ i ∈ F, Tail C κ (a i)) : Tail (F.card * C) κ (∑ i ∈ F, a i) := fun s p => by
  grw [rks_sum_le, Finset.sum_le_sum fun i m => h i m s p]; simp [mul_assoc]

end

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U U' K : Set X} {a b : X → E} {y : X}

variable [SecondCountableTopology X]

end QuaternionForms
