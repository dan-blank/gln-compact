import GaussianModel.FormsAsCovers.ShearedStability.Deformation

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {σ : Stability D} {δ δ' : D → ℝ} {A B C E X Y Z A' B' E' : D} {a b c c' β s : ℝ}

structure Splits (σ : Stability D) (A E B : D) : Prop where
  isExt : IsExt A E B
  below : σ.below (π / 2) A
  above : σ.above (-(π / 2)) B

def Floor (σ : Stability D) (δ : D → ℝ) (b : ℝ) (E : D) : Prop := ∀ ⦃A B⦄, Splits σ A E B → -b ≤ δ A

def Ceil (σ : Stability D) (δ : D → ℝ) (c : ℝ) (E : D) : Prop := ∀ ⦃A B⦄, Splits σ A E B → δ B ≤ c

namespace Splits

theorem right (t : Splits σ A E B) (h : σ.below (π / 2) E) : InHeart σ B := ⟨t.3, t.1.below₃ t.2 h⟩
end Splits

theorem Floor.mono (h : Floor σ δ b E) (l : b ≤ c := by linarith) : Floor σ δ c E := fun _ _ t => by linarith [h t]
theorem Ceil.mono (h : Ceil σ δ b E) (l : b ≤ c := by linarith) : Ceil σ δ c E := fun _ _ t => (h t).trans l
theorem Floor.ceil (h : Floor σ δ b E) (add : TriAdditive δ) : Ceil σ δ (b + δ E) E := fun _ _ t => by linarith [h t, add t.1]
theorem Ceil.floor (h : Ceil σ δ c E) (add : TriAdditive δ) : Floor σ δ (c - δ E) E := fun _ _ t => by linarith [h t, add t.1]

variable [IsTriangulated D]

theorem _root_.RamanujanBound.IsExt.sum (t : IsExt A E B) (t' : IsExt A' E' B') : ∃ Y, IsExt (A ⊞ A') (E ⊞ E') Y ∧ IsExt B Y B' := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨f', _, t'⟩ := t'
  obtain ⟨u, e, x⟩ := nine (.biprod _ _) (.biprod _ _) (biprod.inl_map f f')
  obtain rfl : u = f' := by simpa using biprod.inr ≫= e
  exact ⟨_, ext_cone (biprod.map f u), x.of_iso t.coneIso (.refl _) t'.coneIso⟩

theorem Splits.sum (t : Splits σ A E B) (t' : Splits σ A' E' B') : ∃ Y, Splits σ (A ⊞ A') (E ⊞ E') Y ∧ IsExt B Y B' :=
  have ⟨Y, u, v⟩ := t.1.sum t'.1; ⟨Y, ⟨u, t.2.biprod t'.2, v.above₂ t.3 t'.3⟩, v⟩

theorem Splits.exists_parts (s : Splits σ A Y B) (t : IsExt X Y Z) :
    ∃ A₁ B₁ A₂ B₂, Splits σ A₁ X B₁ ∧ Splits σ A₂ Z B₂ ∧ IsExt B₁ B B₂ := by
  obtain ⟨⟨f, g, u⟩, a, b⟩ := s
  obtain ⟨f', g', t⟩ := t
  have c := σ.cuts (-(π / 2)) (cone (f ≫ g'))
  obtain ⟨A₂, p, q⟩ := (ext_cone (f ≫ g')).assoc' c.1
  obtain ⟨B₁, p', q'⟩ := ((ext_cone (f' ≫ g)).iso₃ (cross u t).some).assoc' c.1
  exact ⟨_, B₁, A₂, _, ⟨p'.inv, c.2.shift _, q'.above₁ b c.3⟩, ⟨q, p.below₂ a c.2.mono, c.3⟩, q'⟩

theorem Ceil.ext (add : TriAdditive δ) (t : IsExt X Y Z) (h : Ceil σ δ c X) (k : Ceil σ δ c' Z) : Ceil σ δ (c + c') Y := fun _ _ s =>
  have ⟨_, _, _, _, p, q, e⟩ := s.exists_parts t; add e ▸ add_le_add (h p) (k q)

theorem Floor.ext (add : TriAdditive δ) (t : IsExt X Y Z) (h : Floor σ δ c X) (k : Floor σ δ c' Z) : Floor σ δ (c + c') Y :=
  ((Ceil.ext add t (h.ceil add) (k.ceil add)).floor add).mono (by linarith [add t])

end FormsAsCovers.Shear
