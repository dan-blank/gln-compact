import Mathlib

open Matrix Polynomial

namespace AbsoluteGrothendieck

section Gauss

variable {F : Type} [NontriviallyNormedField F]

noncomputable def abGaussP (q : F[X]) : NNReal := q.support.sup (fun i => ‖q.coeff i‖₊)

noncomputable def abGaussR (f : RatFunc F) : NNReal := abGaussP f.num / abGaussP f.denom

end Gauss

def polynomialMatrixLatticeLemma : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (m : ℕ) (g : Matrix (Fin m) (Fin m) (RatFunc F)), g.det ≠ 0 →
    ∃ e : Matrix (Fin m) (Fin m) F[X],
      (∀ i j, abGaussR ((g⁻¹ * e.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1) ∧
      abGaussR (g⁻¹ * e.map (algebraMap F[X] (RatFunc F))).det = 1 ∧
      ∃ c : F, c ≠ 0 ∧ ∃ h : F[X], abGaussP h < 1 ∧ e.det = C c * (1 + h)

end AbsoluteGrothendieck
