import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.OpenSubgroupRepresentation
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CharactersOfOrderP

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
@[ext] structure c1G (R : Type) where
  z : R
  a : R
  c : R
  b : R
section
variable {R : Type} [CommRing R]
instance c1M : Mul (c1G R) := ⟨fun x y => ⟨x.z + y.z, x.a + y.a, x.c + y.c + 2 * x.z * y.a, x.b + y.b + x.z * y.c + x.z ^ 2 * y.a⟩⟩
instance c1O : One (c1G R) := ⟨⟨0, 0, 0, 0⟩⟩
instance c1I : Inv (c1G R) := ⟨fun x => ⟨-x.z, -x.a, -x.c + 2 * x.z * x.a, -x.b + x.z * x.c - x.z ^ 2 * x.a⟩⟩
theorem c1_m (x y : c1G R) : x * y = ⟨x.z + y.z, x.a + y.a, x.c + y.c + 2 * x.z * y.a, x.b + y.b + x.z * y.c + x.z ^ 2 * y.a⟩ := rfl
theorem c1_o : (1 : c1G R) = ⟨0, 0, 0, 0⟩ := rfl
theorem c1_i (x : c1G R) : x⁻¹ = ⟨-x.z, -x.a, -x.c + 2 * x.z * x.a, -x.b + x.z * x.c - x.z ^ 2 * x.a⟩ := rfl
instance quadraticPolynomial_group : Group (c1G R) := Group.ofLeftAxioms (fun _ _ _ => by ext <;> simp only [c1_m] <;> ring) (fun _ => by ext <;> simp only [c1_m, c1_o] <;> ring)
  fun _ => by ext <;> simp only [c1_m, c1_o, c1_i] <;> ring
def quadraticGroupCoordEquiv : c1G R ≃ R × R × R × R := ⟨fun x => (x.z, x.a, x.c, x.b), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P]
instance c1F : Finite (c1G (ZMod p)) := .of_equiv _ quadraticGroupCoordEquiv.symm
end ProPGrothendieck.IR.LogKillsPowerClasses
