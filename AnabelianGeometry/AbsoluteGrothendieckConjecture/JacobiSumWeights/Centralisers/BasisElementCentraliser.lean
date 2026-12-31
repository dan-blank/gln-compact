import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.C

open AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def leftTranslationAut (p : ℕ) (P : Type) [Group P] : P →* MulAut (P → Multiplicative (ZMod p)) where
  toFun h :=
    { toFun := fun a q => a (h⁻¹ * q)
      invFun := fun a q => a (h * q)
      left_inv := fun a => by funext q; simp
      right_inv := fun a => by funext q; simp
      map_mul' := fun a b => rfl }
  map_one' := by ext a q; simp
  map_mul' h k := by ext a q; simp [mul_assoc]

@[simp] theorem leftTranslationAut_apply (P : Type) [Group P] (h : P) (a : P → Multiplicative (ZMod p))
    (q : P) : leftTranslationAut p P h a q = a (h⁻¹ * q) := rfl

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.C
