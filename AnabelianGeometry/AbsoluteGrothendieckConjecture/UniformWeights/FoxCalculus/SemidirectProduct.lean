import Mathlib.RepresentationTheory.Basic

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
noncomputable section
variable (p : ℕ)

section
variable {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M]

@[ext] structure semidirectPair (r : Representation (ZMod p) G M) : Type where
  m : M
  y : G

variable {p} (r : Representation (ZMod p) G M)

instance instMulSemidirectPair : Mul (semidirectPair p r) := ⟨fun s t => ⟨s.m + r s.y t.m, s.y * t.y⟩⟩
instance instOneSemidirectPair : One (semidirectPair p r) := ⟨⟨0, 1⟩⟩
instance instInvSemidirectPair : Inv (semidirectPair p r) := ⟨fun s => ⟨-(r s.y⁻¹ s.m), s.y⁻¹⟩⟩

@[simp] theorem semidirect_mul_m (s t : semidirectPair p r) : (s * t).m = s.m + r s.y t.m := rfl
@[simp] theorem semidirect_mul_y (s t : semidirectPair p r) : (s * t).y = s.y * t.y := rfl
@[simp] theorem semidirect_one_m : (1 : semidirectPair p r).m = 0 := rfl
@[simp] theorem semidirect_one_y : (1 : semidirectPair p r).y = 1 := rfl
@[simp] theorem semidirect_inv_m (s : semidirectPair p r) : s⁻¹.m = -(r s.y⁻¹ s.m) := rfl
@[simp] theorem semidirect_inv_y (s : semidirectPair p r) : s⁻¹.y = s.y⁻¹ := rfl

instance instGroupSemidirectPair : Group (semidirectPair p r) where
  mul_assoc s t u := by
    ext
    · simp only [semidirect_mul_m, semidirect_mul_y, map_mul, Module.End.mul_apply, map_add, add_assoc]
    · simp only [semidirect_mul_y, mul_assoc]
  one_mul s := by ext <;> simp
  mul_one s := by ext <;> simp
  inv_mul_cancel s := by ext <;> simp

def crossedHomSection (c : G → M) (hc : ∀ y z, c (y * z) = c y + r y (c z)) : G →* semidirectPair p r where
  toFun y := ⟨c y, y⟩
  map_one' := by
    have h := hc 1 1
    simp only [one_mul, map_one, Module.End.one_apply, left_eq_add] at h
    ext
    · exact h
    · rfl
  map_mul' y z := by
    ext
    · exact hc y z
    · rfl

end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
