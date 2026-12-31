import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt Polynomial
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d : Cusp₂ S} {κ : CuspidalAut S} {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]}
theorem IsCuspCharacter.cj (s : IsCuspCharacter O e ψ) {y z} (m : y ∈ O) (n : z ∈ O) : ψ (y * z * y⁻¹) = ψ z := by
  rw [s.2.1 _ (mul_mem m n) _ (inv_mem m), s.2.1 _ m _ n, s.inv m]; ring
theorem CuspidalAut.PreservesLayerAndCuspClasses.mem (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) {z} (m : z ∈ O) : κ.1.1 z ∈ O := h.1 ▸ ⟨z, m, rfl⟩
variable (K : LayerProperties S O) (x1 : κ.1.2.1 = 1)
include K x1
theorem LayerProperties.bg {x} (i : κ.1.2.2 c = x • c) : κ.1.1 (gn O c) = x * gn O c * x⁻¹ := by
  obtain ⟨k, g, -⟩ := K.cusp c
  rw [g, κ.2.2.2, i, x1, Units.val_one, one_mul]; rfl
theorem LayerProperties.inv (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) (s : IsCuspCharacter O e ψ) {z} (m : z ∈ O) : ψ (κ.1.1 z) = ψ z := K.un e (ψ ∘ κ.1.1) ψ ⟨s.1.comp κ.2.1.continuousOn fun _ => h.mem,
  fun x m y n => by simp only [Function.comp, map_mul, s.2.1 _ (h.mem m) _ (h.mem n)], fun a => by
    obtain ⟨x, m, i⟩ := h.2 a
    rw [Function.comp, K.bg x1 i, s.cj m (K.gm a), s.2.2]⟩ s z m
end
end ProPGrothendieck.AbsoluteGenusZero
