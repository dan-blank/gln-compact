import GaussianModel.MaassForms.TwoLegs.Covers.Defs
import GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import GaussianModel.MaassForms.TwoLegs.Frobenius.EulerProducts
import GaussianModel.MaassForms.TwoLegs.Frobenius.Periods
import GaussianModel.MaassForms.Reduction.Primes.PointExtension
import GaussianModel.Foundations.Motives.Crossings.LocalBounds
import GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory GaussianFoundations.Crossings
open GaussianFoundations.Cross (classes)
open GaussianFoundations.Motives.Conductors (slice)

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {Z : Flow} {p : ℕ} {z : Z}

section
variable {c : GaussianFoundations.Curve L Z} [Arith c] (x : c.Valued Ω) (hp : p.Prime) (l : Z.HasLength (c.periods x) (Real.log p))
include l

include hp in
theorem ae_classes (j : ℕ) (n : 0 < j) : ∀ᵐ z ∂slice c.κTotal p j, z ∈ classes (c.periods x) (j * Real.log p) := by
  have P := l.pos; have pos : 0 < j * Real.log p := by positivity
  have m := (Cross.isCompact_classes (c.isClosed_periods x) (j * Real.log p)).measurableSet
  have le := (Cross.orbits_point x l).le_measure c.crosses_total P.le pos (fun _ => l.multiple j) (Cross.weight_one (binomial c _ _) pos.le)
  rw [Motives.Conductors.slice, ← Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge (t := Z.pos ⁻¹' {j * Real.log p}) (fun _ => Cross.pos_of_classes)
    ((total_level c ⟨p, hp⟩ n.ne').trans_le (by simpa [Set.iUnion_const] using! le)) m.nullMeasurableSet (c.crosses_total.radon.level pos.ne'))]
  exact ae_restrict_mem m

end

variable [Integers.Large L] {Θ : Integers.Theta L} (N : Cover Θ Z)

end Maass.Legs.Frobenius
