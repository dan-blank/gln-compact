import GaussianModel.FormsAsCovers.FormsAtInfinity.Band.GluingTests

namespace FormsAsCovers.Infinity

open CategoryTheory Limits RamanujanBound Tests Finset
open scoped ZeroObject

variable {E : Type*} [Category E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

inductive Filtered : List E → E → Prop
  | nil {M} : IsZero M → Filtered [] M
  | cons {l A B C} : IsExt A B C → Filtered l C → Filtered (A :: l) B

variable {l l' : List E} {M : E} {m : E → ℝ}

theorem Filtered.single (M : E) : Filtered [M] M := .cons (.id_zero M (isZero_zero E)) (.nil (isZero_zero E))

theorem Filtered.le (h : Filtered l M) (n : IsNorm m) : m M ≤ (l.map m).sum := by
  induction h with
  | nil z => simp [n.eq_zero.2 z]
  | cons e _ ih => simpa using (n.le_add e).trans (by gcongr)

variable [IsTriangulated E]

theorem Filtered.split (h : Filtered (l ++ l') M) : ∃ A C, IsExt A M C ∧ Filtered l A ∧ Filtered l' C := by
  induction l generalizing M with
  | nil => exact ⟨0, M, .zero_id (isZero_zero E) M, .nil (isZero_zero E), h⟩
  | cons X l ih =>
    obtain _ | ⟨e, h⟩ := h
    obtain ⟨A, C, e', a, c⟩ := ih h
    obtain ⟨W, w, w'⟩ := e.assoc' e'
    exact ⟨W, C, w', .cons w a, c⟩

variable {Deep : ℕ → E → Prop} {J : ℕ}

variable [IsTriangulated D]

end FormsAsCovers.Infinity
