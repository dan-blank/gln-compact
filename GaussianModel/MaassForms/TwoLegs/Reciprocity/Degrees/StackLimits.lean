import GaussianModel.MaassForms.TwoLegs.Reciprocity.Degrees.Defs
import GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Degrees
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set Line Descent MeasureTheory

variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {u : Spectator k} {T : Frame k G P} {M : Problem k G P}
  {m : Modulus G} {B : Set P} {r : ℝ → ℝ} {U : P → ℝ → k.Sub Unit} {N : ℝ → k.Sub Unit} {X Y : k.Sub Unit} {x : P}

def digit (n : ℕ) (t : ℝ) : Fin (n + 1) := .clamp ⌊t * n⌋₊ n

theorem measurableSet_digit (n a) : MeasurableSet (digit n ⁻¹' {a}) :=
  (measurable_from_nat (f := (Fin.clamp · n))).comp (Nat.measurable_floor.comp (measurable_mul_const _)) (.singleton a)

end Maass.Legs.ReciprocityClassField.Degrees
