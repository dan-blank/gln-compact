import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C MulAut
open ProPGrothendieck.MarkedExtensions₂.B hiding mu
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {k s : MulAut Y.Q} {l m : Y.Q → ℂ_[p]} {e β : ℂ_[p]}
theorem tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (o : IsOpenCharacteristicSubgroup O) (c : ℕ) : ∃ j, ∀ f : Y.Q → ℂ_[p], lgP O c f → Continuous (lg k f) ∧ (∀ n : ℕ, ∀ y, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (f (((k ^ n) ^ p ^ i) y) - f y)) atTop (𝓝 (n * lg k f y))) ∧
    (lg k f = 0 → f ∘ ⇑(k ^ p ^ j) = f) := by
  have ck : ∀ z : Multiplicative ℤ, Continuous ⇑(zpowersHom _ k z) := fun z => by
    obtain ⟨n, a | a⟩ := z.toAdd.eq_nat_or_neg <;> simp only [zpowersHom_apply, a, zpow_neg, zpow_natCast]
    exacts [continuous_coe_pow h.1 n, continuous_inv_mulAut_of_t2 (continuous_coe_pow h.1 n)]
  obtain ⟨d, ρ, R, φ, cR, a, li, b⟩ := exists_basis_over_subfield (SurfaceGroupOuterActions.M.mk_dense (proP_surfaceGroup Y) Y.sf) o.1 ℚ_[p] ℂ_[p] (zpowersHom _ k) ck c fun z => o.2 _ (ck z)
  let M := SenTheoryCharts.Mx (Fin d) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]))
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin d) (Fin d) ℚ_[p], ∀ n : ℕ, u ^ n = R ⇑(k ^ n) ∧ ∀ x : _ → ℂ_[p], lgF φ (lgM (u ^ n) x) = lgF φ x ∘ ⇑(k ^ n) := ⟨ρ (.ofAdd (-1)), fun n => by
    have := a (.ofAdd (-1) ^ n)
    rw [show zpowersHom _ k (.ofAdd (-1) ^ n)⁻¹ = k ^ n by simp, map_pow] at this
    refine ⟨this.1, fun x => funext fun q => ?_⟩
    simp only [Function.comp, scalarCombination_apply, baseChangeMulVec_apply, this.2, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
  have t1 : Tendsto (fun i : ℕ => u ^ p ^ i) atTop (𝓝 1) := by
    have := (cR.tendsto _).comp (tendsto_pi_nhds.2 (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf h))
    rw [show (R fun y => y) = 1 from (hu 0).1.symm] at this
    exact this.congr fun n => (hu _).1.symm
  obtain ⟨A, hA⟩ := exists_log_of_tendsto_pow_one (M := M) t1
  obtain ⟨j, hj⟩ := ((tendsto_iff_norm_sub_tendsto_zero (E := M).1 t1).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).exists
  refine ⟨j, fun f m => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, lgF φ x = f := ((b f).1 m).imp fun x a => (funext (scalarCombination_apply φ x)).trans a
  have t (n : ℕ) y : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (lgF φ x (((k ^ n) ^ p ^ i) y) - lgF φ x y)) atTop (𝓝 (n * lgF φ (lgM A x) y)) := by
    have ct : Continuous fun B : Matrix (Fin d) (Fin d) ℚ_[p] => lgF φ (lgM B x) y := by
      simp only [scalarCombination_apply, baseChangeMulVec_apply]
      exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ => ((continuous_algebraMap _ _).comp (continuous_apply_apply k i)).mul continuous_const).mul continuous_const
    have := (ct.tendsto _).comp (isLog_pow hA n)
    rw [show lgM (C := ℂ_[p]) (n • A) = n • lgM A from map_nsmul (lgM (C := ℂ_[p]) (n := Fin d)) n A, LinearMap.smul_apply, map_nsmul, Pi.smul_apply, nsmul_eq_mul] at this
    refine this.congr fun i => ?_
    show lgF φ (lgM (((p : ℚ_[p]) ^ i)⁻¹ • ((u ^ n) ^ p ^ i - 1 : Matrix (Fin d) (Fin d) ℚ_[p]) : Matrix (Fin d) (Fin d) ℚ_[p]) x) y = _
    rw [matrixLogarithm_scalar_aux, ← pow_mul, ← pow_mul, map_sub, map_one, LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, (hu _).2, map_inv₀, map_pow, map_natCast]
    rfl
  have e : lg k (lgF φ x) = lgF φ (lgM A x) := funext fun y => Tendsto.limUnder_eq (by simpa using t 1 y)
  refine ⟨e ▸ ((b _).2 ⟨_, (funext (scalarCombination_apply φ _)).symm⟩).1, e ▸ t, fun z => ?_⟩
  let S : NonUnitalSubalgebra ℚ_[p] M :=
    { carrier := {B | lgM (C := ℂ_[p]) B x = 0}
      add_mem' := fun {a b : Matrix (Fin d) (Fin d) ℚ_[p]} u v => show lgM (a + b) x = 0 by rw [map_add, LinearMap.add_apply, show lgM a x = 0 from u, show lgM b x = 0 from v, add_zero]
      zero_mem' := show lgM (0 : Matrix (Fin d) (Fin d) ℚ_[p]) x = 0 by rw [map_zero]; rfl
      mul_mem' := fun {a b : Matrix (Fin d) (Fin d) ℚ_[p]} _ v => show lgM (a * b) x = 0 by rw [map_mul, End.mul_apply, show lgM b x = 0 from v, map_zero]
      smul_mem' := fun a (b : Matrix (Fin d) (Fin d) ℚ_[p]) v => show lgM (a • b) x = 0 by rw [map_smul, LinearMap.smul_apply, show lgM b x = 0 from v, smul_zero] }
  have : lgM (u ^ p ^ j - 1) x = 0 := sub_one_mem_of_log_mem S hj (isLog_pow hA _) (nsmul_mem (show lgM A x = 0 from eq_zero_of_scalarCombination_eq_zero φ li (e ▸ z)) _)
  rw [map_sub, map_one, LinearMap.sub_apply, sub_eq_zero] at this
  rw [← (hu _).2, this]; rfl
theorem exists_cr_le_of_isOpen (o : IsOpen (U : Set Y.Q)) : ∃ N ≤ U, IsOpenCharacteristicSubgroup N := exists_characteristic_le_of_isProPSurfaceGroup (proP_surfaceGroup Y) Y.sf U o
variable (U) in
def formSubmodule : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := ⟨⟨⟨{l | IsZeroExtendedHom U l}, fun a b => Ho_of_mem_span (add_mem (Submodule.subset_span a) (Submodule.subset_span b))⟩, Ho_of_mem_span (zero_mem _)⟩, fun t _ a => Ho_of_mem_span (Submodule.smul_mem _ t (Submodule.subset_span a))⟩
section
variable (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s)
include h
theorem eventually_pow_prime_pow_apply_mem_of_isOpen {W : Set Y.Q} (o : IsOpen W) {y} (a : y ∈ W) : ∀ᶠ i in atTop, (s ^ p ^ i) y ∈ W := (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf h y).eventually (o.mem_nhds a)
theorem lg_indicator₂ (o : IsOpen (O : Set Y.Q)) (l : Y.Q → ℂ_[p]) : lg s (Set.indicator O l) = Set.indicator O (lg s l) := funext fun y => by
  by_cases a : y ∈ (O : Set Y.Q)
  · rw [Set.indicator_of_mem a]
    exact congrArg lim (Filter.map_congr ((eventually_pow_prime_pow_apply_mem_of_isOpen h o a).mono fun i b => by simp only [Set.indicator_of_mem a, Set.indicator_of_mem b]))
  · rw [Set.indicator_of_notMem a]
    exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' ((eventually_pow_prime_pow_apply_mem_of_isOpen h (O.isClosed_of_isOpen o).isOpen_compl a).mono fun i b => by simp [a, show _ ∉ (O : Set Y.Q) from b]))
variable (o : IsOpen (U : Set Y.Q))
include o
theorem continuous_log_and_tendsto_difference_quotient (a : IsZeroExtendedHom U l) : Continuous (lg s l) ∧ ∀ y, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (l ((s ^ p ^ i) y) - l y)) atTop (𝓝 (lg s l y)) :=
  let ⟨_, b, c⟩ := exists_cr_le_of_isOpen o; let ⟨_, d⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero h c 2; let ⟨u, v, _⟩ := d l (logarithmCondition_mono (matrixLog_ho a) b le_rfl); ⟨u, by simpa using v 1⟩
theorem log_form_isForm (a : IsZeroExtendedHom U l) : IsZeroExtendedHom U (lg s l) := ⟨(continuous_log_and_tendsto_difference_quotient h o a).1, fun y n => by rw [← Set.indicator_eq_self.2 fun z (u : l z ≠ 0) => not_not.1 (mt (a.2.1 z) u), lg_indicator₂ h o, Set.indicator_of_notMem n], fun x u y v =>
  tendsto_nhds_unique_of_eventuallyEq ((continuous_log_and_tendsto_difference_quotient h o a).2 _) (((continuous_log_and_tendsto_difference_quotient h o a).2 x).add ((continuous_log_and_tendsto_difference_quotient h o a).2 y)) (((eventually_pow_prime_pow_apply_mem_of_isOpen h o u).and (eventually_pow_prime_pow_apply_mem_of_isOpen h o v)).mono fun i b => by
    simp only [map_mul, a.2.2 _ b.1 _ b.2, a.2.2 x u y v]; ring)⟩
theorem lg_add_smul_of_form (a : IsZeroExtendedHom U l) (b : IsZeroExtendedHom U m) (c : ℂ_[p]) : lg s (l + c • m) = lg s l + c • lg s m := funext fun y => Tendsto.limUnder_eq
  ((((continuous_log_and_tendsto_difference_quotient h o a).2 y).add (((continuous_log_and_tendsto_difference_quotient h o b).2 y).const_mul c)).congr fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
omit o h in
theorem log_zero_form : lg s (0 : Y.Q → ℂ_[p]) = 0 := funext fun _ => Tendsto.limUnder_eq (by simp)
end
variable (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) {q : ℤ_[p]ˣ} (hq : HasMultiplier₂ s q)
include h hq
end ProPGrothendieck.SO.F
