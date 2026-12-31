import ForMathlib.Compatibility02.Lemmas

namespace Set

variable {α β : Type*} {s t : Set α} {x y : ℝ}

def CardLE (s : Set α) (x : ℝ) : Prop := s.Finite ∧ (s.ncard : ℝ) ≤ x

theorem CardLE.mono (h : t.CardLE x) (hst : s ⊆ t) (hxy : x ≤ y) : s.CardLE y :=
  ⟨h.1.subset hst, by grw [ncard_le_ncard hst h.1, h.2, hxy]⟩

theorem CardLE.image (h : s.CardLE x) (f : α → β) : (f '' s).CardLE x :=
  ⟨h.1.image f, by grw [ncard_image_le h.1, h.2]⟩

end Set
