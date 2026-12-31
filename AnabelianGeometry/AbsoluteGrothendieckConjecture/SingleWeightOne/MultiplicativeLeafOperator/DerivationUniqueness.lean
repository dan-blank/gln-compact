import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundedDerivations

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem bounded_derivation_eq_zero_of_coordinates {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1)
    (D : MvPowerSeries (Fin g) ℂ_[p] → MvPowerSeries (Fin g) ℂ_[p])
    (hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hadd : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (f + f') = D f + D f')
    (hsmul : ∀ (a : ℂ_[p]), ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D (C a * f) = C a * D f)
    (hbd : ∃ Cd : ℝ, ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      polyradiusGaussNorm (fun _ : Fin g => r) (D f) ≤ Cd * polyradiusGaussNorm (fun _ : Fin g => r) f)
    (hleib : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] g r,
      D (f * f') = D f * f' + f * D f')
    (s : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hs : ∀ k, s k ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hJ : IsUnit (Matrix.det (Matrix.of fun k j : Fin g => coeff (Finsupp.single j 1) (s k))))
    (hDs : ∀ k, D (s k) = 0) : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] g r, D f = 0 := by
  have hch := der_chain D hadd hsmul hleib hr0 hmem hbd
  set J : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) ℂ_[p]) :=
    Matrix.of fun k i => pderiv (R := ℂ_[p]) i (s k) with hJdef
  set w : Fin g → MvPowerSeries (Fin g) ℂ_[p] := fun i => D (X i) with hw
  have hJw : J.mulVec w = 0 := by
    funext k
    rw [Pi.zero_apply, ← hDs k, hch (s k) (hs k)]
    simp [Matrix.mulVec, dotProduct, hJdef, hw]
  have hdet : IsUnit J.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    convert hJ using 2
    ext k j
    simp [hJdef, RingHom.mapMatrix_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
  have hw0 : w = 0 := by
    have := congrArg (J⁻¹.mulVec) hJw
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  intro f hf
  rw [hch f hf]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : D (X i) = 0 := congrFun hw0 i
  rw [this, mul_zero]

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
