import GaussianModel.Foundations.Fibres.Point
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations Lin.Sub

variable {L k : Lin} [Sited L] [Sited k] {D P : Class L} {T ι κ : Type} [Finite ι] [Finite κ]

def forms (C : Class k) (e : T → GaussianFoundations.PPoint D P k) : Families fun _ : T => k where
  Mem {ι} _ Ψ := ∃ (κ : Type) (_ : Finite κ) (Y : k.Sub κ) (X : L.Sub κ) (f : Mat κ ι), C Y ∧ P X ∧ ∀ t, Ψ t = (Y ⊓ e t X).map f
  top {ι} _ := ⟨ι, inferInstance, ⊤, ⊤, 1, C.top, P.top, fun _ => by ext; simp⟩
  inf := by
    rintro ι _ _ _ ⟨κ, _, Y, X, f, y, x, h⟩ ⟨κ', _, Y', X', f', y', x', h'⟩
    refine ⟨_, inferInstance, Y.prod Y' ⊓ ker (f.comp .fst - f'.comp .snd), X.prod X', f.comp .fst, by in_class, by in_class, fun t => ?_⟩
    dsimp only; rw [h, h', (e t).map_prod x x']
    ext z; constructor
    · rintro ⟨⟨x, a, rfl⟩, x', b, e⟩
      exact ⟨Sum.elim x x', ⟨⟨by simpa using ⟨a.1, b.1⟩, by simp [e]⟩, by simpa using ⟨a.2, b.2⟩⟩, by simp⟩
    · rintro ⟨x, ⟨⟨a, k⟩, b⟩, rfl⟩
      exact ⟨⟨_, ⟨a.1, b.1⟩, by simp⟩, _, ⟨a.2, b.2⟩, .symm (by simpa [sub_eq_zero] using k)⟩
  map := by
    rintro ι _ _ _ g _ ⟨κ, _, Y, X, f, y, x, h⟩
    exact ⟨κ, inferInstance, Y, X, g.comp f, y, x, fun t => by ext; simp [h]⟩
  comap := by
    rintro ι _ _ _ g _ ⟨κ, _, Y, X, f, y, x, h⟩
    refine ⟨κ ⊕ ι, inferInstance, Y.prod ⊤ ⊓ ker (f.comp .fst - g.comp .snd), X.prod ⊤, .snd, by in_class, by in_class, fun t => ?_⟩
    dsimp only; rw [h, (e t).map_prod x P.top]
    ext z; constructor
    · rintro ⟨x, a, e⟩
      exact ⟨Sum.elim x z, ⟨⟨by simpa using a.1, by simpa [sub_eq_zero] using e⟩, by simpa using a.2⟩, by simp⟩
    · rintro ⟨x, ⟨⟨a, k⟩, b⟩, rfl⟩
      exact ⟨_, ⟨a.1, b.1⟩, by simpa [sub_eq_zero] using k⟩

variable {C : Class k} {e : T → GaussianFoundations.PPoint D P k}

end Maass.Legs.Frozen
