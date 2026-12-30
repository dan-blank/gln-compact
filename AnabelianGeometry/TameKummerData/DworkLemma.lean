import Mathlib

namespace TameKummerData

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

abbrev PadicBivariateSeries := MvPowerSeries (Fin 2) ℚ_[p]

def Integ (F : PadicBivariateSeries p) : Prop := ∀ k, ‖coeff k F‖ ≤ 1

noncomputable def B4e (i : Fin 2) : PadicBivariateSeries p := X i

noncomputable def B4T (i : Fin 2) : PadicBivariateSeries p := 1 + X i

noncomputable def InvProdSubOne : PadicBivariateSeries p := (B4T p 0 * B4T p 1)⁻¹ - 1

def NN (F : PadicBivariateSeries p) : Prop := ∃ r : PadicBivariateSeries p, Integ p r ∧ F = 1 + B4e p 0 * B4e p 1 * InvProdSubOne p * r

noncomputable def PadicBinomialCoeff (c : ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  (∏ j ∈ Finset.range n, ((c : ℚ_[p]) - j)) / (n.factorial : ℚ_[p])

noncomputable def BinomialPowSubOne (c : ℤ_[p]) (i : Fin 2) : PadicBivariateSeries p :=
  fun k => if k = Finsupp.single i (k i) ∧ 1 ≤ k i then PadicBinomialCoeff p c (k i) else 0

noncomputable def B4subst (u v F : PadicBivariateSeries p) : PadicBivariateSeries p :=
  fun k => ∑ n ∈ Finset.Iic k, coeff n F * coeff k (u ^ (n 0) * v ^ (n 1))

noncomputable def sig (c : ℤ_[p]) (F : PadicBivariateSeries p) : PadicBivariateSeries p := B4subst p (BinomialPowSubOne p c 0) (BinomialPowSubOne p c 1) F

noncomputable def phi (F : PadicBivariateSeries p) : PadicBivariateSeries p := sig p (p : ℤ_[p]) F

noncomputable def PadicBivariateLog (F : PadicBivariateSeries p) : PadicBivariateSeries p :=
  fun k => ∑ n ∈ Finset.range (k 0 + k 1 + 1),
    if n = 0 then 0 else (-1) ^ (n + 1) / (n : ℚ_[p]) * coeff k ((F - 1) ^ n)

noncomputable def LL (F : PadicBivariateSeries p) : PadicBivariateSeries p :=
  C (p : ℚ_[p])⁻¹ * PadicBivariateLog p (F ^ p * (phi p F)⁻¹)

def InJ (m : ℕ) (S : PadicBivariateSeries p) : Prop :=
  ∃ a b : PadicBivariateSeries p, Integ p a ∧ Integ p b ∧
    S = a * (B4T p 0 ^ (p ^ m) - 1) + b * (B4T p 1 ^ (p ^ m) - 1)

end TameKummerData
