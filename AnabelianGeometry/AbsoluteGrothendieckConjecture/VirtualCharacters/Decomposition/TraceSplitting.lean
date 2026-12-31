import Mathlib

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
noncomputable section

open Module

def lin {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    Representation ℂ G (Fin d → ℂ) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' x y := by rw [map_mul, Matrix.toLin'_mul]; rfl

@[simp] theorem lin_apply {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (g : G) : lin ρ g = Matrix.toLin' (ρ g) := rfl

end
end AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
