import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Regrouping

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem restr_sum {g : ℕ} (rh : Fin g → ℝ) {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin g) Cp) (hF : ∀ i ∈ s, IsRestricted rh (F i)) :
    IsRestricted rh (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero (R := Cp) rh
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact isRestricted.add _ (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem polyradiusGaussNorm_sum_le_of_isRestricted {g : ℕ} {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries (Fin g) Cp) (hF : ∀ i ∈ s, IsRestricted rh (F i))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ s, polyradiusGaussNorm rh (F i) ≤ M) :
    polyradiusGaussNorm rh (∑ i ∈ s, F i) ≤ M := by
  refine polyradiusGaussNorm_le_of_forall_le hM fun t => ?_
  have hw := polyradius_prod_pow_pos₂ hrh t
  rw [map_sum, ← le_div_iff₀ hw]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hM hw.le) fun i hi => ?_
  rw [le_div_iff₀ hw]
  exact (norm_coeff_mul_le_polyradiusGaussNorm (hF i hi) t).trans (hb i hi)

theorem polyradiusGaussNorm_one {g : ℕ} {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i) :
    polyradiusGaussNorm rh (1 : MvPowerSeries (Fin g) Cp) = 1 := by
  classical
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_) ?_
  · rw [coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  · have := norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_one (R := Cp) rh) 0
    simpa using this

theorem gauss_pow_eq {g : ℕ} {rh : Fin g → ℝ} (hrh : ∀ i, 0 < rh i)
    {F : MvPowerSeries (Fin g) Cp} (hF : IsRestricted rh F) (m : ℕ) :
    polyradiusGaussNorm rh (F ^ m) = polyradiusGaussNorm rh F ^ m := by
  induction m with
  | zero => simp [polyradiusGaussNorm_one hrh]
  | succ m ih =>
    rw [pow_succ, polyradiusGaussNorm_mul hrh (isRestricted_pow_and_gaussNorm_pow_le₂ rh hrh hF m).1 hF, ih, pow_succ]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
