import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Substitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.ChainRule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {l : Fin (m + 1) → PowerSeries CC}

theorem powerSeries_hasSubst_X (i : Fin (m + 1)) : PowerSeries.HasSubst (X i : PS m CC) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

theorem inVariable_mul₂ (i : Fin (m + 1)) (f g : PowerSeries CC) : (inV i (f * g) : PS m CC) = inV i f * inV i g :=
  PowerSeries.subst_mul (powerSeries_hasSubst_X i) f g
theorem inVariable_C (i : Fin (m + 1)) (c : CC) : (inV i (PowerSeries.C c) : PS m CC) = C c := by
  classical
  ext I
  rw [coeff_inVariable₂, coeff_C, PowerSeries.coeff_C]
  by_cases h : I = 0
  · simp [h]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (by rw [h1, h2, Finsupp.single_zero]) h
    · rfl
    · rfl

theorem coordSubst_comp {u : Fin (m + 1) → PowerSeries CC} (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0)
    (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (f : PS m CC) :
    sb u (sb l f) = sb (fun i => PowerSeries.subst (u i) (l i)) f := by
  rw [coordSubst_eq_subst, coordSubst_eq_subst, coordSubst_eq_subst, subst_comp_subst_apply (nu_hasSubst h0) (nu_hasSubst hu)]
  congr 1
  funext i
  exact coordSubst_inVariable hu i (l i)

variable [CharZero CC]

theorem pderiv_inVariable (i j : Fin (m + 1)) (g : PowerSeries CC) :
    pderiv (R := CC) j (inV i g : PS m CC) = if i = j then inV i (PowerSeries.derivative (R := CC) g) else 0 := by
  rw [inV, PointsSpecialisationsForms.FormalCoordinates₂.pderiv_powerSeries_subst_chain_rule j g (by simp)]
  split_ifs with h
  · subst h
    rw [pderiv_X_self, mul_one]
    rfl
  · rw [pderiv_X_of_ne h, mul_zero]

theorem pderiv_coordSubst (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (j : Fin (m + 1)) (f : PS m CC) :
    pderiv (R := CC) j (sb l f) = sb l (pderiv (R := CC) j f) * inV j (PowerSeries.derivative (R := CC) (l j)) := by
  rw [coordSubst_eq_subst, PointsSpecialisationsForms.FormalCoordinates₂.pderiv_subst_chain_rule₃ (nu_Z_cc h0), Finset.sum_eq_single j]
  · rw [nuZ, pderiv_inVariable, if_pos rfl]
    rfl
  · intro i _ hi
    rw [nuZ, pderiv_inVariable, if_neg hi, mul_zero]
  · simp

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
