import GaussianModel.FormsAsCovers.ShearedStability.Defs
import GaussianModel.Ramanujan.Descent.LineDescent

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {A B C E T O P M : D} {θ φ a b a' b' w η κ : ℝ} {n : ℕ}

namespace Point
variable (L : Point D)

theorem ext_biprod (A B : D) : IsExt (L.fib A) (L.fib (A ⊞ B)) (L.fib B) := by
  obtain ⟨c, e, t⟩ := nine (.biprod A B) ((IsTri.biprod A B).map L.up) (L.comm biprod.inl)
  rw [← L.comm, cancel_epi] at e
  rwa [e] at t

variable {L}

namespace Descends

theorem mono (h : L.Descends σ M a b) (l : a ≤ a') (l' : b ≤ b') : L.Descends σ M a' b' :=
  have ⟨V, W, e, x, y⟩ := h; ⟨V, W, e, x.trans l, y.trans l'⟩

theorem ext (t : IsExt A B C) : L.Descends σ A a b → L.Descends σ C a' b' → L.Descends σ B (a + a') (b + b') :=
  fun ⟨V, W, e, x, y⟩ ⟨V', W', e', x', y'⟩ => ⟨V ⊞ V', W ⊞ W', fun ζ h => by linarith [h t, e ζ h, e' ζ h, h (L.ext_biprod V V'), h.biprod W W'],
    by linarith [σ.isNorm.le_add (L.ext_biprod V V')], by rw [σ.mass_biprod]; linarith⟩

end Descends

variable (t : σ.Turns σ.toSlicing L.up.obj (π / 6))
include t

end Point
end FormsAsCovers.Shear
