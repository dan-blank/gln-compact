import GaussianModel.FormsAsCovers.Period.Divisors.Square
import GaussianModel.FormsAsCovers.Period.Divisors.ThetaProfileDensity

namespace FormsAsCovers.Period

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Powers.Bands

variable {L : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}

theorem Delay.main {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') {ψ : Z → ℝ} {r K ε : ℝ} (test : ψ ∈ Zeros.flowTestFunctions Z) (start : Starts r ψ)
    (k : 2 ≤ K) (e : 0 < ε) : ∃ θ θ', IsTheta R.curve.square θ ∧ IsTheta R.curve.square θ' ∧ Starts r (θ - θ') ∧ Bands.Bound (1 / 4) ε (θ - θ' - ψ) ∧
      ∃ M, Bands.Bound (-K) M (θ - θ') := exists_theta_profile_approx (exists_spectrum R).choose_spec test start k e

end FormsAsCovers.Period
