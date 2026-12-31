import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P)
def Cusp₂ : Type := {c : ℤ_[p] → P // ∃ i q, ∀ t, c t = q * S.c i (ofAdd t) * q⁻¹}
instance : MulAction P (Cusp₂ S) where
  smul q c := ⟨fun t => q * c.1 t * q⁻¹, by obtain ⟨i, y, h⟩ := c.2; exact ⟨i, q * y, fun t => by simp [h, mul_assoc]⟩⟩
  one_smul c := Subtype.ext (funext fun t => show 1 * c.1 t * 1⁻¹ = _ by simp)
  mul_smul x y c := Subtype.ext (funext fun t => show x * y * c.1 t * (x * y)⁻¹ = x * (y * c.1 t * y⁻¹) * x⁻¹ by simp [mul_assoc])
def CuspidalAut : Subgroup (MulAut P × ℤ_[p]ˣ × Equiv.Perm (Cusp₂ S)) where
  carrier := {κ | Continuous κ.1 ∧ Continuous κ.1.symm ∧ ∀ a t, κ.1 (a.1 t) = (κ.2.2 a).1 (κ.2.1 * t)}
  one_mem' := ⟨continuous_id, continuous_id, fun a t => by simp⟩
  mul_mem' {x y} h k := ⟨h.1.comp k.1, k.2.1.comp h.2.1, fun a t => by simp [k.2.2, h.2.2, mul_assoc]⟩
  inv_mem' {x} h := ⟨h.2.1, h.1, fun a t => x.1.injective (by simp [h.2.2])⟩
variable {S} (κ : CuspidalAut S) (O : Subgroup P)
def CuspidalAut.mp : Subgroup P := O.map κ.1.1.toMonoidHom
variable (S)
variable {S}
end
def ForAllGenusZeroSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P : Type) [Group P] [TopologicalSpace P], CuspidalExtension.ProPSurfaceGroup p 0 r P → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P), T p (n + 3) P S
end ProPGrothendieck.AbsoluteGenusZero
