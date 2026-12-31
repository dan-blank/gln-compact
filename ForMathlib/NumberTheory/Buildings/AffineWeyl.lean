import ForMathlib.NumberTheory.Buildings.Affine.Defs

namespace Science.Buildings.AffineWeyl

variable {n : ℕ} {i j : ZMod (n + 1)} {k : ℤ} {W : Type*} [Group W]

variable (hn : 0 < n) (cs : CoxeterSystem (affineA n) W)

@[simp] theorem act_simple (i : ZMod (n + 1)) (k : ℤ) : act hn cs (cs.simple i) k = refl i k := by
  rw [act, CoxeterSystem.lift_apply_simple]
  rfl

omit hn cs

variable (hn : 0 < n) (cs : CoxeterSystem (affineA n) W)

end Science.Buildings.AffineWeyl
