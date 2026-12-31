import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

noncomputable section
namespace SteinbergRankThree.Separation.Coords.Charts
open GaussianFoundations MeasureTheory Finset

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {ι : Type} [Fintype ι] (ch : 𝒞.Charts ι)

def Apart (P : Val K) (y : ι → CMPoint) (c : Set Addr) (κ : ℝ) (r : (ι → Addr) → (ι → Addr) → Prop) : Prop := ch.Sep P y c κ fun u s => ∀ u' ∈ s, r u u'

variable {ch} {P : Val K} {y : ι → CMPoint} {c c' : Set Addr} {κ κ' : ℝ} {r r' : (ι → Addr) → (ι → Addr) → Prop}

theorem Apart.of_sep {R} (h : ch.Sep P y c κ R) (k : ∀ u, R u {u' | r u u'}) : ch.Apart P y c κ r :=
  ch.mono h le_rfl le_rfl fun u _ _ a => ⟨_, a, k u⟩

theorem Apart.mono (h : ch.Apart P y c κ r) (a : c' ⊆ c) (b : κ ≤ κ') (k : ∀ u u', r' u u' → r u u') : ch.Apart P y c' κ' r' :=
  ch.mono h a b fun u s _ e => ⟨s, le_rfl, fun u' m => k u u' (e u' m)⟩

theorem Apart.or (h : ch.Apart P y c κ r) (h' : ch.Apart P y c κ' r') : ch.Apart P y c (κ + κ') fun u u' => r u u' ∨ r' u u' :=
  .of_sep (ch.add h h') fun u => ⟨{u' | r u u'}, {u' | r' u u'}, fun _ => id, fun _ => id, fun _ => id⟩

theorem Apart.sum {α : Type*} (s : Finset α) {κ : α → ℝ} {r : α → (ι → Addr) → (ι → Addr) → Prop} (h : ∀ a ∈ s, ch.Apart P y c (κ a) (r a)) :
    ch.Apart P y c (∑ a ∈ s, κ a) fun u u' => ∃ a ∈ s, r a u u' := by
  classical
  induction s using Finset.induction with
  | empty => exact .of_sep (ch.zero P y c) (by simp)
  | insert a s n ih => simpa [sum_insert n] using (h a (by simp)).or (ih fun b m => h b (by simp [m]))

end SteinbergRankThree.Separation.Coords.Charts
