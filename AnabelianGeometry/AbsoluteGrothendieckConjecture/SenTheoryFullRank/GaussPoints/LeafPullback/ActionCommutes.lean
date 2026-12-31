import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}


section Char

variable (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)

theorem subst_one_of_hasSubst {a : Fin (d + 1 + e) → S.PS} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries (Fin (d + 1 + e)) Cp) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

theorem norm_coord_le_one_of_mem_lat_zero {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) : ∀ i, ‖a i‖ ≤ 1 :=
  fun i => by simpa using ha i

theorem map_nsmul_eq_pow_of_mem_lat (Φ : padicRationalSpace p S.h → S.PS) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Φ (a + b) = Φ a * Φ b) {a : padicRationalSpace p S.h}
    (ha : a ∈ S.lat 0) (m : ℕ) : Φ (m • a) = Φ a ^ m := by
  induction m with
  | zero => rw [zero_smul, hΦ0, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, hΦ _ (AddSubgroup.nsmul_mem _ ha m) _ ha, ih, pow_succ]

theorem map_sum_eq_prod_of_mem_lat (Φ : padicRationalSpace p S.h → S.PS) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Φ (a + b) = Φ a * Φ b) {ι : Type*} (s : Finset ι)
    (v : ι → padicRationalSpace p S.h) (hv : ∀ i, v i ∈ S.lat 0) :
    Φ (∑ i ∈ s, v i) = ∏ i ∈ s, Φ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, hΦ0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      hΦ _ (hv i) _ (AddSubgroup.sum_mem _ fun j _ => hv j), ih]

theorem pi_single_one_mem_lat_zero₂ (i : Fin S.h) : (Pi.single i 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro k
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

end Char

section Act

variable (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L)

theorem smul_coeff_eq_map_toRingHom (σ : G) (F : S.PS) :
    (fun I => σ • coeff I F : S.PS) = MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_map]
  rfl

theorem X_mem_integralPowerSeries (i : Fin S.g) : (X i : S.PS) ∈ S.integralPowerSeries := by
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem hasSubst_leaf_act_X (σ : G) : HasSubst (fun i : Fin S.g => Y.act σ (X i)) :=
  hasSubst_of_constantCoeff_zero fun i => by
    show constantCoeff (Y.act σ ((⟨X i, X_mem_integralPowerSeries i⟩ : S.integralPowerSeries) : S.PS)) = 0
    rw [Y.act_int]
    exact L.actR_X σ _ (constantCoeff_X i)

theorem leaf_act_eq_subst_map (σ : G) (F : S.PS) :
    Y.act σ F = subst (fun i => Y.act σ (X i))
      (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) F) := by
  rw [Y.act_subst, smul_coeff_eq_map_toRingHom]

theorem leaf_act_one (σ : G) : Y.act σ 1 = 1 := by
  rw [leaf_act_eq_subst_map Y σ 1, map_one, ← coe_substAlgHom (hasSubst_leaf_act_X Y σ), map_one]

theorem leaf_act_sub (σ : G) (F F' : S.PS) : Y.act σ (F - F') = Y.act σ F - Y.act σ F' := by
  rw [leaf_act_eq_subst_map Y σ (F - F'), leaf_act_eq_subst_map Y σ F, leaf_act_eq_subst_map Y σ F', map_sub,
    subst_sub (hasSubst_leaf_act_X Y σ)]

end Act

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
