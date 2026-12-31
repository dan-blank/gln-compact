import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.ReducedDivisors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
structure ArtinSchreierExponent₂ (p : ℕ) where
  ν : ℕ
  two : 2 ≤ ν
  nd : ¬ p ∣ ν
variable {p : ℕ} [Fact p.Prime] (κ : ArtinSchreierExponent₂ p)
def ArtinSchreierPoint₂ : Type := {x : PrimeFieldAlgClosure p × PrimeFieldAlgClosure p // x.2 ^ p - x.2 = x.1 ^ κ.ν}
abbrev Rb : Type := AdjoinRoot (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X])
variable {κ} in
def mE (E : ArtinSchreierPoint₂ κ →₀ ℤ) : Ideal (Rb κ) := E.prod fun x n => Ideal.span {AdjoinRoot.mk _ (C (X - C x.1.1)), AdjoinRoot.mk _ (X - C (C x.1.2))} ^ n.toNat
variable {κ}
theorem ArtinSchreierExponent₂.ne : κ.ν ≠ 0 := by have := κ.two; omega
theorem artinSchreier_irreducible₂ : Irreducible (X ^ p - X - C (X ^ κ.ν) : (PrimeFieldAlgClosure p)[X][X]) := by
  have hp : p.Prime := Fact.out
  have mo : (X ^ κ.ν - C (X ^ p - X) : (PrimeFieldAlgClosure p)[X][X]).Monic := monic_X_pow_sub_C _ κ.ne
  have pr := (Ideal.span_singleton_prime X_ne_zero).2 (prime_X (R := PrimeFieldAlgClosure p))
  have h : Irreducible (X ^ κ.ν - C (X ^ p - X) : (PrimeFieldAlgClosure p)[X][X]) := irreducible_of_eisenstein_criterion pr (by rw [mo.leadingCoeff]; exact (Ideal.ne_top_iff_one _).1 pr.ne_top) (fun n hn => by
      rw [degree_X_pow_sub_C κ.ne.bot_lt, Nat.cast_lt] at hn
      rw [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C, zero_sub]
      split_ifs
      · exact neg_mem (Ideal.mem_span_singleton.2 (dvd_sub (dvd_pow_self _ hp.ne_zero) dvd_rfl))
      · simp) (by rw [degree_X_pow_sub_C κ.ne.bot_lt]; exact Nat.cast_pos.2 κ.ne.bot_lt) (fun h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C_zero] at h
      simpa [coeff_X_pow, hp.one_lt.ne, κ.ne.symm] using X_pow_dvd_iff.1 h 1 one_lt_two) mo.isPrimitive
  have := (Associated.refl _).neg_right.irreducible ((MulEquiv.irreducible_iff (Bivariate.swap (R := PrimeFieldAlgClosure p))).2 h)
  convert this using 1
  simp [Bivariate.swap_X, Bivariate.swap_Y]
instance a0_dom : IsDomain (Rb κ) := AdjoinRoot.isDomain_of_prime artinSchreier_irreducible₂.prime
def a0_ev (x : ArtinSchreierPoint₂ κ) : Rb κ →+* PrimeFieldAlgClosure p := AdjoinRoot.lift (evalRingHom x.1.1) x.1.2 (by simp [-map_pow, x.2])
end ProPGrothendieck.CurvesOverTowers.N
