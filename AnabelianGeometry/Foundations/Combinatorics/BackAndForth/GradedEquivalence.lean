import Mathlib

namespace PadicSections
namespace G
namespace GradedDefinability

variable {O : Type}

def FinClOn (P : O → Prop) (E : O → O → Prop) : Prop :=
  ∃ (T : Type) (_ : Finite T) (f : O → T), ∀ o o', P o → P o' → (E o o' ↔ f o = f o')

def Step (Ext E0 E : O → O → Prop) (o o' : O) : Prop :=
  E0 o o' ∧ (∀ x, Ext o x → ∃ x', Ext o' x' ∧ E x x') ∧ (∀ x', Ext o' x' → ∃ x, Ext o x ∧ E x x')

def Lev (Ext E0 : O → O → Prop) : ℕ → O → O → Prop
  | 0 => E0
  | r + 1 => Step Ext E0 (Lev Ext E0 r)

theorem lev_equiv (Ext E0 : O → O → Prop) (h0 : Equivalence E0) :
    ∀ r, Equivalence (Lev Ext E0 r)
  | 0 => h0
  | r + 1 => by
    have ih := lev_equiv Ext E0 h0 r
    refine ⟨fun o => ⟨h0.refl o, fun x hx => ⟨x, hx, ih.refl x⟩, fun x hx => ⟨x, hx, ih.refl x⟩⟩,
      fun {o o'} h => ⟨h0.symm h.1, fun x hx => ?_, fun x hx => ?_⟩,
      fun {o o' o''} h h' => ⟨h0.trans h.1 h'.1, fun x hx => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨y, hy, hE⟩ := h.2.2 x hx
      exact ⟨y, hy, ih.symm hE⟩
    · obtain ⟨y, hy, hE⟩ := h.2.1 x hx
      exact ⟨y, hy, ih.symm hE⟩
    · obtain ⟨y, hy, hE⟩ := h.2.1 x hx
      obtain ⟨z, hz, hE'⟩ := h'.2.1 y hy
      exact ⟨z, hz, ih.trans hE hE'⟩
    · obtain ⟨y, hy, hE⟩ := h'.2.2 x hx
      obtain ⟨z, hz, hE'⟩ := h.2.2 y hy
      exact ⟨z, hz, ih.trans hE' hE⟩

def BigOn (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (Ext : O → O → Prop) (n : ℕ) : Prop :=
  ∀ (o : ℕ → O), (∀ i, sz (o i) = n) → ∀ (X Y : ℕ → Set O),
    (∀ i, X i ⊆ {x | Ext (o i) x} ∧ Y i ⊆ {x | Ext (o i) x} ∧
      (i : ℕ∞) ≤ (X i).encard ∧ (i : ℕ∞) ≤ (Y i).encard) →
    ∃ x y : ℕ → O, (∀ i, x i ∈ X i ∧ y i ∈ Y i) ∧ Iso x y

end GradedDefinability
end G
end PadicSections
