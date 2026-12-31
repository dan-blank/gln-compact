import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Logarithm

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem continuous_addHom_eq_zero_of_basis {n : ℕ} (F : padicRationalSpace p n →+ ℂ_[p]) (hF : Continuous F)
    (h1 : ∀ i, F (Pi.single i 1) = 0) (a : padicRationalSpace p n) : F a = 0 := by
  have hsum : a = ∑ i, Pi.single i (a i) := (Finset.univ_sum_single a).symm
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  set Gh : ℚ_[p] →+ ℂ_[p] := F.comp (AddMonoidHom.single (fun _ : Fin n => ℚ_[p]) i) with hGh
  have hGc : Continuous Gh := by
    refine hF.comp (continuous_pi fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [AddMonoidHom.single_apply, Pi.single_eq_same]
      exact continuous_id
    · simp only [AddMonoidHom.single_apply, Pi.single_apply, hj, if_false]
      exact continuous_const
  have hG1 : Gh 1 = 0 := by simp [hGh, h1 i]
  have hQ : ∀ q : ℚ, Gh (q : ℚ_[p]) = 0 := by
    intro q
    have := map_ratCast_smul Gh ℚ_[p] ℂ_[p] q (1 : ℚ_[p])
    rw [smul_eq_mul, mul_one] at this
    rw [this, hG1, smul_zero]
  have hfun : (Gh : ℚ_[p] → ℂ_[p]) = fun _ => 0 :=
    (Padic.denseRange_ratCast p).equalizer hGc continuous_const (funext hQ)
  have := congrFun hfun (a i)
  simpa [hGh] using this

theorem mvPowerSeries_map_pderiv {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {h : ℕ}
    (i : Fin h) (f : MvPowerSeries (Fin h) K) :
    MvPowerSeries.map φ (pderiv (R := K) i f) = pderiv (R := K') i (MvPowerSeries.map φ f) := by
  ext n
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem derivation_sum_apply_eq_sum {g : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (D : ι → Derivation R (MvPowerSeries (Fin g) R) (MvPowerSeries (Fin g) R)) (f : MvPowerSeries (Fin g) R) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem vectorFieldDerivation_eq_sum_pderiv {g : ℕ} (gc : Fin g → MvPowerSeries (Fin g) Cp) (f : MvPowerSeries (Fin g) Cp) :
    vectorFieldDerivation gc f = ∑ k, gc k * pderiv (R := Cp) k f := by
  unfold vectorFieldDerivation
  rw [derivation_sum_apply_eq_sum]
  rfl

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
