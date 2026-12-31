import Mathlib
noncomputable section
namespace ProPGrothendieck.FieldOfNormsTowers
open Function Set Filter Topology Polynomial
open scoped Classical
section
variable (k C : Type) [Field k] [NormedField C] [Algebra k C]
def Iso : Subgroup (C ≃ₐ[k] C) where
  carrier := {g | ∀ a, ‖g a‖ = ‖a‖}
  mul_mem' g h a := (g _).trans (h a)
  one_mem' _ := rfl
  inv_mem' {g} h a := by simpa using (h (g⁻¹ a)).symm
def IsometricAut : Type := Iso k C
instance : Group (IsometricAut k C) := inferInstanceAs (Group (Iso k C))
instance : MulSemiringAction (IsometricAut k C) C := inferInstanceAs (MulSemiringAction (Iso k C) C)
instance : TopologicalSpace (IsometricAut k C) := .induced (fun g a => (g • a : C)) inferInstance
variable {C}
variable {k} [IsUltrametricDist C]
variable (V : ℝ → Subgroup (IsometricAut k C)) (φ : Subgroup (IsometricAut k C) → ℝ → ℝ)
end
end ProPGrothendieck.FieldOfNormsTowers
