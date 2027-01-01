import Mathlib

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance cl_nz : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
