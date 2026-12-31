import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MaximalIdealGaussNorms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.InfinitelyDivisibleUnits

namespace AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Pw

variable (p) {h : ℕ}

theorem hasSubst_const_X_padicSeries (j : Fin h) : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j

theorem padicBinomialPow_add (j : Fin h) (a b : ℤ_[p]) :
    onePlusXPadicPow p j (a + b) = onePlusXPadicPow p j a * onePlusXPadicPow p j b := by
  unfold onePlusXPadicPow
  rw [padicBinomialSeries_add, subst_mul (hasSubst_const_X_padicSeries p j)]

theorem padicBinomialPow_zero (j : Fin h) : onePlusXPadicPow p j 0 = 1 := by
  unfold onePlusXPadicPow
  rw [padicBinomialSeries_zero, ← coe_substAlgHom (hasSubst_const_X_padicSeries p j), map_one]

theorem padicBinomialPow_one (j : Fin h) : onePlusXPadicPow p j 1 = 1 + X j := by
  unfold onePlusXPadicPow
  rw [binomialSeries_one_eq_one_add_X, ← coe_substAlgHom (hasSubst_const_X_padicSeries p j), map_add, map_one, coe_substAlgHom,
    subst_X (hasSubst_const_X_padicSeries p j)]

theorem constantCoeff_padicBinomialPow (j : Fin h) (a : ℤ_[p]) : constantCoeff (onePlusXPadicPow p j a) = 1 := by
  have h0 : constantCoeff (subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h))
      (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1)) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_const_X_padicSeries p j) (fun _ => constantCoeff_X j)
      (by rw [map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self])
  have h1 : subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) (1 : MvPowerSeries (Fin 1) ℤ_[p]) = 1 := by
    rw [← coe_substAlgHom (hasSubst_const_X_padicSeries p j), map_one]
  rw [subst_sub (hasSubst_const_X_padicSeries p j), h1, map_sub, map_one, sub_eq_zero] at h0
  exact h0

theorem constantCoeff_prod_padicBinomialPow (c : Fin h → ℤ_[p]) :
    constantCoeff (∏ j, onePlusXPadicPow p j (c j)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ => constantCoeff_padicBinomialPow p j (c j)

theorem sub_hs (c : Fin h → Fin h → ℤ_[p]) :
    HasSubst (fun i : Fin h => (∏ j, onePlusXPadicPow p j (c i j)) - 1) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [map_sub, constantCoeff_prod_padicBinomialPow, map_one, sub_self]

end Pw

section Char

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)}

def latticeCoord {n : ℕ} (a : padicRationalSpace p n) (j : Fin n) : ℤ_[p] :=
  if hx : ‖a j‖ ≤ 1 then (⟨a j, hx⟩ : ℤ_[p]) else 0

theorem latticeCoord_of {n : ℕ} {a : padicRationalSpace p n} (ha : ∀ i, ‖a i‖ ≤ 1) (j : Fin n) :
    ((latticeCoord a j : ℤ_[p]) : ℚ_[p]) = a j := by
  simp [latticeCoord, ha j]

theorem latticeCoord_add₂ {n : ℕ} {a b : padicRationalSpace p n} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (j : Fin n) : latticeCoord (a + b) j = latticeCoord a j + latticeCoord b j := by
  have hab : ∀ i, ‖(a + b) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  apply Subtype.ext
  rw [PadicInt.coe_add, latticeCoord_of hab, latticeCoord_of ha, latticeCoord_of hb]
  rfl

theorem latticeCoord_zero {n : ℕ} (j : Fin n) : latticeCoord (0 : padicRationalSpace p n) j = 0 := by
  apply Subtype.ext
  rw [latticeCoord_of (fun i => by simp)]
  rfl

theorem latticeCoord_single {n : ℕ} (i j : Fin n) :
    latticeCoord (Pi.single i 1 : padicRationalSpace p n) j = if j = i then 1 else 0 := by
  have hs : ∀ k, ‖(Pi.single i 1 : padicRationalSpace p n) k‖ ≤ 1 := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  apply Subtype.ext
  rw [latticeCoord_of hs]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

variable {h : ℕ} (hg : S.g = h) (hh : S.h = h)

end Char

end

end AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly
