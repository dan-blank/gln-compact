import Mathlib

open Classical

namespace TameKummerData

structure MField (p : ℕ) (Ω W0 KK : Type) [Field Ω] [Field W0] [Algebra W0 Ω] [CommGroup KK] where
  mu : Subgroup Ωˣ
  br : Ωˣ →* KK
  eq_one_iff_mem_mu : ∀ x : Ωˣ, br x = 1 ↔ x ∈ mu
  mu_le : ∀ x ∈ mu, ∃ r : W0, algebraMap W0 Ω r = (x : Ω)
  neg_one_mem : (-1 : Ωˣ) ∈ mu
  pow_inj : ∀ x ∈ mu, x ^ p = 1 → x = 1
  cyclo : ∀ k : ℕ, Irreducible (Polynomial.cyclotomic (p ^ k) W0)

end TameKummerData
