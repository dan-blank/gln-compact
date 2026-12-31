import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.Coefficients
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.UnconditionalSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.FromGeometry
import AutomorphicForms.GeneralLinear.BridgeTransfers.WeakTransfers

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.Link
open GeneralLinearForms.Descent hiding auxiliary_assembly_step_holds degs was indM waP spl unr fl frame4
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
variable {K : Type} [Field K] [NumberField K]

theorem powerSum_ind_res_eq_mul (v : Pl ℚ) (j : ℕ) : ∃ m ≤ Module.finrank ℚ K, (j = 0 → 0 < m) ∧ ∀ γ, ps j (IR K γ v) = (m : ℕ) * ps j (γ v) := by
  have D := Descent.degs K
  have nt := numberFieldPlaces_aux_holds ℚ K
  choose T _ hT using D.fib
  refine ⟨∑ w ∈ T v, if w.asIdeal.inertiaDeg (𝓞 ℚ) ∣ j then w.asIdeal.inertiaDeg (𝓞 ℚ) else 0, ?_, ?_, fun γ => ?_⟩
  · rw [← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v)]
    refine Finset.sum_le_sum fun w _ => ?_
    have := w.isPrime
    split_ifs
    · exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
    · exact Nat.zero_le _
  · rintro rfl
    obtain ⟨w, hw⟩ := nt.2.1 v
    exact Finset.sum_pos (fun u _ => by simpa using (nt.2.2 u).1) ⟨w, (hT v w).2 hw⟩
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, RootPowerSums.ps_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [res, (hT v w).1 hw, Multiset.bind_map, FunctorialLifts₂.ps_bind]
    simp only [RootPowerSums.ps_roots (nt.2.2 w).1]
    rw [Multiset.sum_map_mul_left, FunctorialLifts₂.ps]

variable [RamH]

theorem unitary {Y : RealIsobaricSum K} {v a} (h : Y.HasIsobaricSatakeParameters v a) (n1 : ∀ z ∈ a, ‖z‖ = 1) : Y.Unitary := fun i => by
  obtain ⟨b, hb, e⟩ := h
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 ((hb i).1.symm ▸ (Y.f i).pos : 0 < (b i).card)
  have hq : (1 : ℝ) < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds K).1 v)
  have := n1 _ (e ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩)
  rw [norm_mul, unr K _ v _ (hb i) z hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_zero (q v),
    Real.rpow_right_inj (by linarith) hq.ne'] at this
  exact neg_eq_zero.1 this

theorem inverseRootRules_of_weakInduction₂ (wi : WeakInduction ℚ K) (c6 : AdelicTransferComparison.UnramifiedBaseChangeTransfer ℚ K) : InductionRestrictionRules K := by
  have D := degs K
  have A := s_lr K (unr K)
  have ind := LocalRootsTwistInduction.induce A (s_lr ℚ (unr ℚ)) wi
  have up := fun (γ : Sys ℚ) (h : IsWeaklyAutomorphic γ) => isWeaklyAutomorphic_baseChange D (was K) (fl K) (fun f _ => (c6 f).imp fun _ => Eventually.of_forall) h
  choose T _ hT using D.fib
  refine ⟨powerSum_ind_res_eq_mul, fun v hv γ => ?_, up, fun α h => (ind α h).1, fun S r c γ hc e v hv => ?_⟩
  · rw [IR, inductionToRat_eq_sum_nthRoots hT, ← RootPowerSums.sum_ramificationIdx_mul_inertiaDeg₂ (hT v), Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨a, b⟩ := hv w ((hT v w).1 hw)
    have : Polynomial.nthRoots 1 = fun z : ℂ => ({z} : Multiset ℂ) := funext fun z => by simp [Polynomial.nthRoots]
    simpa [res, a, b, (hT v w).1 hw, this] using Multiset.bind_singleton (s := γ v) id
  · have off := D.up _ (ev_notMem S)
    have rs : ∀ w : Pl K, w.under (𝓞 ℚ) ∉ S → res K γ w = (∑ i, res K (c i)) w := fun w hw => by
      simp only [Finset.sum_apply, res, e _ hw]
      exact map_sum (Multiset.mapAddMonoidHom _) _ _
    have wγ : IsWeaklyAutomorphic γ := (IsWeaklyAutomorphic.sum Finset.univ c fun i _ => (hc i).wa).congr ((ev_notMem S).mono fun u hu => by simp [e u hu])
    rw [IR, (ind _ (up γ wγ)).2, inductionToRat_eq_sum_nthRoots hT, inductionToRat_eq_sum_nthRoots hT]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw : w.under (𝓞 ℚ) ∉ S := (hT v w).1 hw ▸ hv
    rw [A.congr _ _ (off.mono rs), RootPowerSums.lr_sum A _ _ fun i => up _ (hc i).wa, rs w hw, Finset.sum_apply, Finset.sum_apply]
    refine congrArg (Multiset.bind · _) (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨f, hf⟩ := (hc i).1
    obtain ⟨Y, s⟩ := c6 f
    have u : Y.Unitary := unitary (s w _ (hf _ hw)) fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_pow, (hc i).2 _ hw y hy, one_pow]
    exact (A.sat Y (res K (c i)) ⟨u, off.mono fun x hx => s x _ (hf _ hx)⟩).2 w _ (s w _ (hf _ hw))

end GeneralLinearForms.UnderRamanujan
