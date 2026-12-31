import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module
open scoped Pointwise commutatorElement
@[ext] structure WeightedHeisenbergGroup (n n' : ℕ) {U R : Type} [CommGroup U] [CommRing R] (φ : U →* R) where
  (a b c : R)
  u : U
section
variable {n n' : ℕ} {U R : Type} [CommGroup U] [CommRing R] {φ : U →* R}
instance : Mul (WeightedHeisenbergGroup n n' φ) := ⟨fun x y => ⟨x.a + φ x.u ^ n * y.a, x.b + φ x.u ^ n' * y.b, x.c + φ x.u ^ n * φ x.u ^ n' * y.c + x.a * φ x.u ^ n' * y.b, x.u * y.u⟩⟩
instance : One (WeightedHeisenbergGroup n n' φ) := ⟨⟨0, 0, 0, 1⟩⟩
instance : Inv (WeightedHeisenbergGroup n n' φ) := ⟨fun x => ⟨-φ x.u⁻¹ ^ n * x.a, -φ x.u⁻¹ ^ n' * x.b, φ x.u⁻¹ ^ n * φ x.u⁻¹ ^ n' * (x.a * x.b - x.c), x.u⁻¹⟩⟩
theorem WeightedHeisenbergGroup.mul_def (x y : WeightedHeisenbergGroup n n' φ) : x * y = ⟨x.a + φ x.u ^ n * y.a, x.b + φ x.u ^ n' * y.b, x.c + φ x.u ^ n * φ x.u ^ n' * y.c + x.a * φ x.u ^ n' * y.b, x.u * y.u⟩ := rfl
theorem WeightedHeisenbergGroup.one_def : (1 : WeightedHeisenbergGroup n n' φ) = ⟨0, 0, 0, 1⟩ := rfl
theorem WeightedHeisenbergGroup.inv_def (x : WeightedHeisenbergGroup n n' φ) : x⁻¹ = ⟨-φ x.u⁻¹ ^ n * x.a, -φ x.u⁻¹ ^ n' * x.b, φ x.u⁻¹ ^ n * φ x.u⁻¹ ^ n' * (x.a * x.b - x.c), x.u⁻¹⟩ := rfl
instance : Group (WeightedHeisenbergGroup n n' φ) := Group.ofLeftAxioms
  (fun x y z => by simp only [WeightedHeisenbergGroup.mul_def, map_mul, mul_pow, WeightedHeisenbergGroup.mk.injEq, mul_assoc x.u, and_true]; refine ⟨?_, ?_, ?_⟩ <;> ring)
  (fun x => by simp [WeightedHeisenbergGroup.mul_def, WeightedHeisenbergGroup.one_def]) fun x => by simp only [WeightedHeisenbergGroup.mul_def, WeightedHeisenbergGroup.inv_def, WeightedHeisenbergGroup.one_def, WeightedHeisenbergGroup.mk.injEq, inv_mul_cancel, and_true]; refine ⟨?_, ?_, ?_⟩ <;> ring
end
end ProPGrothendieck.KummerCharacters₂.E
