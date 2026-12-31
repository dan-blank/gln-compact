import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.PolynomialBounds
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rho_nonneg (e : ℕ) : 0 ≤ rho p e := one_div_nonneg.mpr (Nat.cast_nonneg _)

theorem rho_anti {e e' : ℕ} (he : e ≤ e') : rho p e' ≤ rho p e := by
  unfold rho
  have hp := (Fact.out : p.Prime).pos
  have h1 : 0 < (p ^ e).totient := Nat.totient_pos.mpr (pow_pos hp _)
  have h2 : (p ^ e).totient ≤ (p ^ e').totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp _)) (Nat.totient_dvd_of_dvd (pow_dvd_pow p he))
  exact one_div_le_one_div_of_le (by exact_mod_cast h1) (by exact_mod_cast h2)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
