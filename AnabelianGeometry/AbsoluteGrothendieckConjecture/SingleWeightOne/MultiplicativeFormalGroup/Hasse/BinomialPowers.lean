import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness MvPowerSeries Finset

noncomputable section

theorem coeff_substX {K : Type*} [CommRing K] {n : ℕ} (i : Fin n)
    (g : MvPowerSeries (Fin 1) K) (e : Fin n →₀ ℕ) :
    coeff e (subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin n) K)) g) =
      if e = Finsupp.single i (e i) then coeff (Finsupp.single 0 (e i)) g else 0 := by
  classical
  have ha : HasSubst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin n) K)) :=
    hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X i)
  rw [coeff_subst ha]
  have hprod : ∀ d : Fin 1 →₀ ℕ,
      (d.prod fun _ k => (X i : MvPowerSeries (Fin n) K) ^ k) = X i ^ (d 0) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_one]
  simp_rw [hprod, X_pow_eq, coeff_monomial]
  split_ifs with he
  · rw [finsum_eq_single _ (Finsupp.single 0 (e i))]
    · simp [← he]
    · intro d hd
      rw [if_neg, smul_zero]
      intro h
      apply hd
      apply Finsupp.ext
      intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      rw [Finsupp.single_eq_same]
      have := congrArg (fun K : Fin n →₀ ℕ => K i) h
      simpa using this.symm
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg, smul_zero]
    intro h
    apply he
    rw [h]
    simp

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
