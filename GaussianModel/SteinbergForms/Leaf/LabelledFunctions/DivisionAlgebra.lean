import GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Data
import GaussianModel.SteinbergForms.ConstantLabels.AdelicActions
import GaussianModel.SteinbergForms.ArithmeticGroups.Approximations
import GaussianModel.SteinbergForms.ArithmeticGroups.Volume

noncomputable section
namespace SteinbergForms.SplitPrime
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory Leaf
open SteinbergRankThree (AdicField)
open scoped Pointwise MatrixGroups

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

variable (B) in
@[ext] structure Motion where
  shift : B
  turn : Gamma B

namespace Motion

instance instMul : Mul (Motion B) := ⟨fun a b => ⟨a.shift + b.shift * a.turn.1.1⁻¹, a.turn * b.turn⟩⟩
instance instOne : _root_.One (Motion B) := ⟨0, 1⟩
instance instInv : Inv (Motion B) := ⟨fun a => ⟨-a.shift * a.turn.1.1, a.turn⁻¹⟩⟩

theorem mul_def (a b : Motion B) : a * b = ⟨a.shift + b.shift * a.turn.1.1⁻¹, a.turn * b.turn⟩ := rfl
theorem one_def : (1 : Motion B) = ⟨0, 1⟩ := rfl
theorem inv_def (a : Motion B) : a⁻¹ = ⟨-a.shift * a.turn.1.1, a.turn⁻¹⟩ := rfl

instance instGroup : Group (Motion B) := .ofLeftAxioms (by simp [mul_def, add_mul, mul_assoc, add_assoc]) (by simp [mul_def, one_def]) (by simp [mul_def, one_def, inv_def])

instance : Countable (Motion B) :=
  have := Cyclic.countable B; Function.Surjective.countable (f := fun p : B × Gamma B => ⟨p.1, p.2⟩) fun a => ⟨(a.1, a.2), rfl⟩

variable {S : Finset (Ideles.Place F)}

instance : SMul (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) := ⟨fun a x => (NormOneGroup.of _ a.turn * x.1, Alg.of _ a.shift + x.2 * Alg.of _ a.turn.1.1⁻¹)⟩

theorem smul_def (a : Motion B) (x : NormOneGroup B (Away S) × Alg B (Away S)) : a • x = (NormOneGroup.of _ a.turn * x.1, Alg.of _ a.shift + x.2 * Alg.of _ a.turn.1.1⁻¹) := rfl

instance : MulAction (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) where
  one_smul := by simp [smul_def, one_def]
  mul_smul := by simp [smul_def, mul_def, add_mul, mul_assoc, add_assoc]

instance : RamanujanBound.IsAdelic (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) :=
  isAdelic_affine fun a => ⟨a.turn, 1, a.turn.1.1⁻¹, 0, 0, a.shift, by simp [smul_def, add_comm]⟩

theorem measurePreserving (a : Motion B) : MeasurePreserving fun x : NormOneGroup B (Away S) × Alg B (Away S) => a • x := by
  refine (measurePreserving_mul_left volume _).prod ((measurePreserving_add_left volume (Alg.of (Away S) a.shift)).comp
    (f := (· * Alg.of _ a.turn.1.1⁻¹)) ⟨by fun_prop, Measure.ext fun s m => ?_⟩)
  have := Addr.volume_mul_right (NormOneGroup.of (Away S) a.turn).1 s
  rw [Measure.map_apply (by fun_prop) m, ← Set.image_eq_preimage_of_inverse (f := (· * Alg.of _ a.turn.1.1)) (fun _ => by simp [mul_assoc, ← map_mul])
    fun _ => by simp [mul_assoc, ← map_mul]]
  exact this.trans (by rw [show ∀ g : NormOneGroup B (Away S), modulus g.1 = 1 from fun g => by simp]; simp)

instance : MeasurableConstSMul (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) := ⟨fun a => a.measurePreserving.measurable⟩
instance : SMulInvariantMeasure (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) volume := ⟨fun a _ m => a.measurePreserving.measure_preimage m.nullMeasurableSet⟩

end Motion

variable [𝔭 : SteinbergRankThree.Datum] (P : SplitPrime B 𝔭.ℓ) {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] [HasLabels K]

end SteinbergForms.SplitPrime
