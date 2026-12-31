import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem val_fact_pow (r : ℕ) : (p - 1) * padicValNat p (p ^ r).factorial = p ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : p.Prime := Fact.out
    rw [pow_succ', padicValNat_factorial_mul, mul_add, ih]
    have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    have h2 : 1 ≤ p := hp.one_le
    have h3 : 1 ≤ p * p ^ r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by positivity))
    zify [h1, h2, h3]
    ring

end

end AbsoluteGrothendieck.UniformSenBounds.Core
