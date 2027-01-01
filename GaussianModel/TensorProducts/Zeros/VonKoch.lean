import Mathlib
import GaussianModel.AllRanks.Statement
import GaussianModel.TensorProducts.Zeros.Recurrences
import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.Theta.Rational

noncomputable section
namespace GaussianTensorProducts
open Filter Topology Asymptotics Real Finset NumberField
open Statement (Primes)

theorem val_eq (v : Primes) : v.val = Rat.HeightOneSpectrum.primesEquiv v := GaussianFoundations.Theta.pnorm_rat v
theorem prime_val (v : Primes) : v.val.Prime := val_eq v ▸ Subtype.prop _
@[simp] theorem place_val (v : Primes) : place v.val = v := (Equiv.symm_apply_eq _).2 ((dite_eq_left (prime_val v)).trans (Subtype.ext (val_eq v)))
end GaussianTensorProducts
