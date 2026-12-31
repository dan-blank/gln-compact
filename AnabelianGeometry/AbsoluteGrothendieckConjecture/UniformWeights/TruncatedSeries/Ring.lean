import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section

def truncatedWordSeries (p : ℕ) [Fact p.Prime] (R n : ℕ) : Type := W0 R n → ℂ_[p]

variable {p : ℕ} [Fact p.Prime] {R n : ℕ}

instance instAddCommGroupTruncatedSeries : AddCommGroup (truncatedWordSeries p R n) := inferInstanceAs (AddCommGroup (W0 R n → ℂ_[p]))
instance instModuleTruncatedWordSeries : Module ℂ_[p] (truncatedWordSeries p R n) := inferInstanceAs (Module ℂ_[p] (W0 R n → ℂ_[p]))

instance instRingTruncatedWordSeries : Ring (truncatedWordSeries p R n) :=
  { instAddCommGroupTruncatedSeries with
    mul := fun x y => (truncMul (K := ℂ_[p]) x y : W0 R n → ℂ_[p])
    one := (truncOne : W0 R n → ℂ_[p])
    mul_assoc := fun x y z => truncMul_assoc (K := ℂ_[p]) x y z
    one_mul := fun x => truncOne_truncMul (K := ℂ_[p]) x
    mul_one := fun x => truncMul_truncOne (K := ℂ_[p]) x
    left_distrib := fun x y z => truncMul_add (K := ℂ_[p]) x y z
    right_distrib := fun x y z => add_truncMul (K := ℂ_[p]) x y z
    zero_mul := fun x => zero_truncMul (K := ℂ_[p]) x
    mul_zero := fun x => truncMul_zero (K := ℂ_[p]) x }

instance instAlgebraTruncatedWordSeries : Algebra ℂ_[p] (truncatedWordSeries p R n) :=
  Algebra.ofModule (fun a x y => smul_truncMul (K := ℂ_[p]) a x y) (fun a x y => truncMul_smul (K := ℂ_[p]) a x y)

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
