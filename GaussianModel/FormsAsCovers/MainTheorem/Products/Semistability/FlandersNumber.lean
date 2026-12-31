import GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.ConvexMinimiser
import GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.CorrespondenceLengths

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

variable {L L' L'' : Type*} [Row L] [Row L'] [Row L''] {w : Weight} {A A' X X' : L} {S : L → L'} {e ζ : ℝ} {k : ℕ}

theorem Close.refl (A : L) : Close A A 0 := ⟨le_rfl, by simp, by simp, by simp⟩

theorem Close.mono (c : Close A A' ζ) (l : ζ ≤ e) : Close A A' e := ⟨c.le, by linarith [c.len], by linarith [c.φ], by linarith [c.wide]⟩

theorem Close.sup_right (c : Close X X' ζ) (N : L) : Close (X ⊔ N) (X' ⊔ N) ζ := by
  simpa only [← sup_assoc, sup_of_le_left c.le] using c.sup (le_sup_left (b := N))

theorem Close.eq (c : Close X X' 0) (w : Weight) : w.val X' = w.val X := by simpa [sub_eq_zero] using c.val w

theorem Close.low (a : Close A A' 0) (x : Close X X' 0) : Low w A X e ↔ Low w A' X' e :=
  ⟨fun h N l => (x.sup_right N).eq w ▸ h (a.le.trans l), fun h N l => by
    have := h (le_sup_left (b := N))
    rwa [(x.sup_right _).eq, sup_left_comm, (a.sup l).eq, (a.sup (l.trans le_sup_right)).eq] at this⟩

theorem Covers.comp {S : L' → L''} (c : Covers S k ζ) (mono : Monotone S) {n : ℕ} (f : Fin (n + 1) → Map L L') {Γ : L → L'} (h : ∀ X Y, Γ X ≤ Y ↔ ∀ i, (f i).map X ≤ Y) :
    Covers (S ∘ Γ) (k * (n + 1)) ((n + 1) * ζ) := fun A X l => by
  have le X := (h X _).1 le_rfl
  obtain ⟨Z, a, b, near, cover⟩ := c ((h A (Γ X)).2 fun i => ((f i).mono l).trans (le X i))
  have key (s : Finset (Fin (n + 1))) : ∃ Y C, A ≤ Y ∧ Y ≤ X ∧ len X - len Y ≤ #s * ζ ∧ C ≤ Γ X ∧ (∀ i ∈ s, (f i).map Y ≤ Z ∧ (f i).map X ≤ C) ∧
      ∀ ⦃w e⦄, Low w A X e → Low w (Γ A) C (#s * e) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨X, Γ A, l, le_rfl, by simp, a.trans b, by simp, fun _ _ _ => by simpa using Low.of_le le_rfl⟩
    | cons i s _ ih =>
      obtain ⟨Y, C, p, q, r, t, u, v⟩ := ih
      rw [card_cons]; push_cast
      refine ⟨Y ⊓ (f i).comap Z, (f i).map X ⊔ C, le_inf p ((f i).gc.le_u ((le A i).trans a)), inf_le_left.trans q, ?_, sup_le (le X i) t,
        (forall_mem_cons ..).2 ⟨⟨(f i).gc.l_le inf_le_right, le_sup_left⟩, fun j m => ⟨((f j).mono inf_le_left).trans (u j m).1, (u j m).2.trans le_sup_right⟩⟩,
        fun w e k => ((k.map _ (le A i)).sup (v k)).mono le_rfl (by linarith)⟩
      linarith [(f i).len_eq Y Z, len_mono (sup_le (((f i).mono q).trans (le X i)) b)]
  obtain ⟨Y, C, p, q, r, t, u, v⟩ := key univ
  cases t.antisymm ((h ..).2 fun i => (u i (mem_univ i)).2)
  refine ⟨Y, p, q, by simpa using r, fun w e k => (cover (v k)).imp fun C c => ⟨(mono ((h ..).2 fun i => (u i (mem_univ i)).1)).trans c.1, c.2.1, ?_⟩⟩
  simpa [mul_assoc] using c.2.2

structure Drift (T : L → L') (z : Map L L') (A B : L) (η : ℝ) : Prop where
  mono : Monotone T
  le (I : L) : z.map I ≤ T I
  left : ex (T A) (z.map A) ≤ η
  right : ex (T B) (z.map B) ≤ η
  into : ex (B ⊓ z.comap (z.map A)) A ≤ η

end FormsAsCovers.Summit.Products
