import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.RingHom
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.InvariantDerivations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.ChainRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem pderiv_binomialSeries_log_eq (j m : Fin h) (a : ℤ_[p]) :
    pderiv (R := ℤ_[p]) m (onePlusXPadicPow p j a) =
      subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h))
        (pderiv (R := ℤ_[p]) 0 (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)) *
        pderiv (R := ℤ_[p]) m (X j : padicIntMvPowerSeries p h) := by
  have ha : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j
  have hch := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain ha (fun _ => constantCoeff_X j) m
    (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)
  rw [Fin.sum_univ_one] at hch
  exact hch

theorem one_add_X_mul_pderiv_binomialSeries_log_self (j : Fin h) (a : ℤ_[p]) :
    (1 + X j) * pderiv (R := ℤ_[p]) j (onePlusXPadicPow p j a) = C a * onePlusXPadicPow p j a := by
  have ha : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j
  rw [pderiv_binomialSeries_log_eq, pderiv_X_self, mul_one]
  have hd := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.one_add_X_mul_pderiv_padicBinomialSeries (RingHom.id ℤ_[p]) a
  have h2 := congrArg (subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h))) hd
  have h1 : subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) (1 : MvPowerSeries (Fin 1) ℤ_[p]) = 1 := by
    rw [← coe_substAlgHom ha, map_one]
  rw [subst_mul ha, subst_mul ha, subst_add ha, subst_X ha, subst_C, h1] at h2
  exact h2

theorem pderiv_binomialSeries_log_of_ne {j m : Fin h} (hmj : m ≠ j) (a : ℤ_[p]) :
    pderiv (R := ℤ_[p]) m (onePlusXPadicPow p j a) = 0 := by
  rw [pderiv_binomialSeries_log_eq, pderiv_X_of_ne (Ne.symm hmj), mul_zero]

theorem log_dprod (c : Fin h → ℤ_[p]) (m : Fin h) :
    (1 + X m) * pderiv (R := ℤ_[p]) m (∏ j, onePlusXPadicPow p j (c j)) = C (c m) * ∏ j, onePlusXPadicPow p j (c j) := by
  classical
  have hQ : pderiv (R := ℤ_[p]) m (∏ j ∈ Finset.univ.erase m, onePlusXPadicPow p j (c j)) = 0 := by
    refine Finset.prod_induction _ (fun f => pderiv (R := ℤ_[p]) m f = 0) (fun f g hf hg => ?_) ?_ ?_
    · rw [Derivation.leibniz, hf, hg, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro j hj
      exact pderiv_binomialSeries_log_of_ne (Ne.symm (Finset.ne_of_mem_erase hj)) _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Derivation.leibniz, hQ,
    smul_zero, zero_add, smul_eq_mul]
  rw [show ∀ A B : padicIntMvPowerSeries p h, (1 + X m) * (A * B) = A * ((1 + X m) * B) from
    fun A B => by ring, one_add_X_mul_pderiv_binomialSeries_log_self]
  ring

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
