import GaussianModel.Foundations.Statement.GaloisSystems
import GaussianModel.MaassForms.Adelic.Matrix
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.BaseField.Divisors
import GaussianModel.Foundations.Sheaves.Reduction.Defs

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def power (p : RayPrime) (θ : ℝ) : L.Div := (θ * Real.log p) • (W.wide datum.emb).div (some p.ideal)

theorem power_eq (p : RayPrime) (θ : ℝ) : power W p θ = (θ * Real.log p / fldDeg) • W.primes.div p := by
  rw [power, W.primes_div, smul_smul, div_mul_cancel₀ _ (mod_cast fldDeg_pos.ne')]

structure Modulus (V : L.Div) : Prop extends PosDiv V where
  finite : ∃ (S : Finset Nat.Primes) (c : ℝ), V ≤ c • ∑ p ∈ S, W.splitting.div p

variable {W} 

end RankTwoForms.Planes
