import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxData

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo Finset

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def sumLettersToWord {h : ℕ} : Fin h ⊕ (Fin h × Fin h) → nonemptyWordLe h 2
  | Sum.inl i => wordOfLetter i
  | Sum.inr x => wordOfPair x.1 x.2

def wordToSumLetters {h : ℕ} : nonemptyWordLe h 2 → Fin h ⊕ (Fin h × Fin h)
  | ⟨[i], _⟩ => Sum.inl i
  | ⟨[i, l], _⟩ => Sum.inr (i, l)
  | ⟨[], hw⟩ => False.elim (by simp at hw)
  | ⟨_ :: _ :: _ :: _, hw⟩ => False.elim (by simp at hw)

def sumLettersEquivWord (h : ℕ) : Fin h ⊕ (Fin h × Fin h) ≃ nonemptyWordLe h 2 where
  toFun := sumLettersToWord
  invFun := wordToSumLetters
  left_inv x := by rcases x with i | ⟨i, l⟩ <;> rfl
  right_inv w := by
    rcases w with ⟨w, hw⟩
    match w, hw with
    | [i], _ => rfl
    | [i, l], _ => rfl
    | [], hw => exact False.elim (by simp at hw)
    | _ :: _ :: _ :: _, hw => exact False.elim (by simp at hw)

theorem additive_eq_zero_of_vanish_on_free_basis {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    (hF1 : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {d : ℕ} {b : Fin d → (⊤ : Subgroup V)} (hb : IsFreeProPBasis p ⊤ d b)
    (χ : V → ℂ_[p]) (hc : Continuous χ) (hadd : ∀ u v, χ (u * v) = χ u + χ v)
    (hb0 : ∀ i, χ (b i : V) = 0) (v : V) : χ v = 0 := by
  have h1 : χ 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    linear_combination -this
  let K : Subgroup (⊤ : Subgroup V) :=
    { carrier := {x | χ (x : V) = 0}
      mul_mem' := fun {a c} ha hc' => by
        show χ ((a : V) * (c : V)) = 0
        rw [hadd, ha, hc', add_zero]
      one_mem' := h1
      inv_mem' := fun {a} ha => by
        show χ ((a : V)⁻¹) = 0
        have := hadd (a : V)⁻¹ a
        rw [inv_mul_cancel, h1, ha, add_zero] at this
        exact this.symm }
  have hK : IsClosed (K : Set (⊤ : Subgroup V)) :=
    isClosed_eq (hc.comp continuous_subtype_val) continuous_const
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  exact mem_closed_subgroup_of_basis_mem p hF1 hV hb K hK hb0 ⟨v, Subgroup.mem_top v⟩

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
