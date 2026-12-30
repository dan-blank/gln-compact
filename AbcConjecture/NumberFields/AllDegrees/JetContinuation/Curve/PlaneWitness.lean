import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement
import AbcConjecture.NumberFields.AllDegrees.Slope.FibreRepresentative

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace PlaneWitness

theorem injective_pair {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section Shear

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_top {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hne
    have h : top β' ≠ top β := fun h => hne (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem shearRows_eq_rowShear (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : Witt p)
    (w : Matrix σ A (Witt p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    shearRows top bot t w α = rowShear (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [shearRows, rowShear, sum_ite_top hinj β]
    simp
  · simp [shearRows, rowShear, hsep]

theorem mixed_eq_rowShear (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : Witt p)
    (w : Matrix σ A (Witt p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    rowShear (top β) (bot β) (t' - u) (shearRows top bot u w) α = rowShear (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [shearRows, rowShear, sum_ite_top hinj β]
    simp [hsep]
    ring
  · simp [shearRows, rowShear, hsep]

end Shear

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → NameSampleSpace → ZMod (p ^ n)}

theorem point_eq_of_rows (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (Witt p)} (hM : IsFrame M) (hM' : IsFrame M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZ hM hs, hr.sub Z M' (Function.Embedding.subtype S) a hZ hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

end PlaneWitness

end AbcNumberFields.DegreeFree.Continued.Curve
