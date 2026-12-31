import AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import AbelianVarieties.ThetaFunctions.Computability.Primes
import AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import AbelianVarieties.ThetaFunctions.ThetaSeries.QuasiPeriods
import AbelianVarieties.ThetaFunctions.ThetaSeries.SectionsLemmas

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : Fld} [NumberField M] {E : ℚ → Qb} {θ : RationalVectorPair n → Qb}
  {Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)} {e : Qb →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalVectorPair n)} {R : Finset (RationalVectorPair n)} {F : V n → ℂ}

omit [Fintype n] [DecidableEq n] in
theorem re_add_ratVector (a b : RationalVectorPair n) : re (a + b) = re a + re b := by ext <;> simp [re]

omit [DecidableEq n] in
theorem sym_re_re (a b : RationalVectorPair n) : sym (re a) (re b) = sy a b := by simp [sym, sy, re, dotProduct]

theorem denseRange_re : DenseRange (re : RationalVectorPair n → V n) :=
  dense_isRat.mono fun _ => WAll.re_rat

end ConjugateThetaModels
