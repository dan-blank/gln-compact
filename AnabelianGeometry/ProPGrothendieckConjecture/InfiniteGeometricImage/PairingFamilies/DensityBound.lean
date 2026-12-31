import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative MulAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped Classical
theorem exists_fiber_le_norm_index_stabilizer_mul {Γ X X' K : Type} [Group Γ] [MulAction Γ X] [MulAction Γ X'] [Fintype X] [DecidableEq X] [Fintype X'] [NormedField K] [IsUltrametricDist K] (π : X' → X) (e : ∀ (γ : Γ) y, π (γ • y) = γ • π y) (f : X' → K)
    (i : ∀ (γ : Γ) y, f (γ • y) = f y) (x : X) {c : ℝ} (c0 : 0 < c) (h : c ≤ ‖(stabilizer Γ x).index * ∑ y with π y = x, f y‖) : ∃ y, π y = x ∧ c ≤ ‖(stabilizer Γ y).index * f y‖ := by
  have o : ∀ {Z : Type} [MulAction Γ Z] [Fintype Z] (F : Z → K), (∀ (γ : Γ) z, F (γ • z) = F z) → ∀ z, ∑ w with w ∈ orbit Γ z, F w = (stabilizer Γ z).index * F z := fun F a z => by
    rw [Finset.sum_congr rfl fun w m => show F w = F z from let ⟨γ, b⟩ := (Finset.mem_filter.1 m).2; b ▸ a γ z, Finset.sum_const, nsmul_eq_mul, index_stabilizer, Set.ncard_eq_toFinset_card', Set.filter_mem_univ_eq_toFinset]
  rw [← o (fun x => ∑ y with π y = x, f y) fun γ z => (Finset.sum_equiv (toPerm γ) (by simp [e]) (by simp [i])).symm, Finset.sum_fiberwise_eq_sum_filter _ _ π f, Finset.sum_filter,
    ← Finset.sum_fiberwise _ (Quotient.mk (orbitRel Γ X'))] at h
  have : Nonempty (Quotient (orbitRel Γ X')) := by_contra fun n => by simp [not_nonempty_iff.1 n, c0.not_ge] at h
  obtain ⟨⟨y⟩, -, b⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun q => ∑ y with Quotient.mk (orbitRel Γ X') y = q, if π y ∈ ({w | w ∈ orbit Γ x} : Finset X) then f y else 0
  replace h := h.trans b
  simp only [show ∀ w, Quotient.mk (orbitRel Γ X') w = Quot.mk _ y ↔ w ∈ orbit Γ y from fun w => Quotient.eq] at h
  rw [o _ fun γ z => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, i, ← orbit_eq_iff, orbit_smul]] at h
  split_ifs at h with m
  · obtain ⟨γ, m⟩ := mem_orbit_symm.1 (Finset.mem_filter.1 m).2
    exact ⟨γ • y, (e γ y).trans m, by rwa [i, index_stabilizer, orbit_smul, ← index_stabilizer]⟩
  · simp [c0.not_ge] at h
theorem pow_relIndex_mem_and_eq_zpow_mul_of_central {Γ : Type} [Group Γ] (T : Subgroup Γ) {c : Γ} (z : c ∈ Subgroup.center Γ) : c ^ T.relIndex (.zpowers c ⊔ T) ∈ T ∧ ∀ γ ∈ .zpowers c ⊔ T, ∃ i : ℤ, ∃ t ∈ T, γ = c ^ i * t := by
  have : (Subgroup.zpowers c).Normal := ⟨fun y m g => by rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 z m) g, mul_inv_cancel_right]⟩
  have := Subgroup.normal_subgroupOf_of_le_normalizer (sup_le (Subgroup.zpowers_le.2 (Subgroup.center_le_normalizer (T : Set Γ) z)) T.le_normalizer)
  exact ⟨(T.subgroupOf _).pow_index_mem ⟨c, Subgroup.mem_sup_left (Subgroup.mem_zpowers c)⟩, fun γ m => let ⟨_, ⟨i, a⟩, t, b, d⟩ := (Subgroup.normal_mul _ T).le m; ⟨i, t, b, by rw [← d, ← a]⟩⟩
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O : Subgroup Y.Q}
theorem padicInt_unit_eq_one_of_isOfFinOrder_of_toZMod (p2 : p ≠ 2) {u : ℤ_[p]ˣ} (f : IsOfFinOrder u) (h : PadicInt.toZMod u.1 = 1) : u = 1 := OrbifoldSurfaceGroup.padicUnit_eq_one_of_isOfFinOrder p2 _ f (by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero])
theorem v1_cm : Continuous (PadicInt.toZMod (p := p)) := continuous_of_continuousAt_zero _ (Filter.tendsto_def.2 fun s m => Filter.mem_of_superset ((IsLocalRing.isOpen_maximalIdeal ℤ_[p]).mem_nhds (zero_mem _)) fun a o => by
  rw [Set.mem_preimage, show PadicInt.toZMod a = _ from PadicInt.ker_toZMod.ge o]; simpa using m)
variable (I O) in
def conjugateDensity (a b g : Y.Q) : ℚ_[p] := I O (a ^ O.index) ((g * b * g⁻¹) ^ O.index) / O.index ^ 2
variable (h : IsIntersectionPairingFamily I) (cr : IsOpenCharacteristicSubgroup O) (a b g : Y.Q)
include cr
theorem index_ne_zero_and_pow_index_mem : O.index ≠ 0 ∧ ∀ y, y ^ O.index ∈ O := have := normal_of_Cr cr; have := O.quotient_finite_of_isOpen cr.1; ⟨Subgroup.index_ne_zero_of_finite, O.pow_index_mem⟩
include h
theorem pairing_pow_eq_mul_sum_conjugateDensity (o : IsOpen (U : Set Y.Q)) (le : O ≤ U) [Fintype (U ⧸ O.subgroupOf U)] {m n : ℕ} (ma : a ^ m ∈ U) (mb : (g * b * g⁻¹) ^ n ∈ U) :
    (I U (a ^ m) ((g * b * g⁻¹) ^ n) : ℚ_[p]) = m * n * ∑ q : U ⧸ O.subgroupOf U, conjugateDensity I O a b (q.out⁻¹ * g) := by
  obtain ⟨i0, i1⟩ := index_ne_zero_and_pow_index_mem cr
  have := ((h U o).2.2.2.1 O le cr.1 _ (i1 a)).2.2 ((g * b * g⁻¹) ^ O.index) fun y _ => (normal_of_Cr cr).conj_mem' _ (i1 _) y
  rw [AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype] at this
  have e := (intersectionPairing_pow_pow h o ma mb O.index O.index).symm.trans (by rw [pow_right_comm, pow_right_comm _ n, intersectionPairing_pow_pow h o (le (i1 _)) (le (i1 _)), this])
  simp only [conjugateDensity, conj_pow] at e ⊢
  rw [← Finset.sum_div, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.2 i0)), mul_comm, sq]
  simpa [mul_assoc] using congrArg (algebraMap ℤ_[p] ℚ_[p]) e
theorem conjugateDensity_invariant_of_hasMultiplier_one {q} {k : MulAut Y.Q} (m : HasMultiplier₂ k 1) (ea : q * k a * q⁻¹ = a) (eb : k b = b) {o} (w : o ∈ O) : conjugateDensity I O a b (o * (q * k g)) = conjugateDensity I O a b g := by
  replace m := multiplier_Hm_mul (hasMultiplier_conj_one q) m
  have := (h O cr.1).2.2.1 _ _ m (Ke_of_Cr cr m.1) (a ^ O.index) ((g * b * g⁻¹) ^ O.index)
  rw [map_pow, show (conj q * k) a = a from ea, ← congrFun (form_comp_conj (u_ho h cr.1 ((index_ne_zero_and_pow_index_mem cr).2 a)) w), Function.comp_apply, map_pow, map_pow] at this
  exact congrArg (fun z : ℤ_[p] => (z : ℚ_[p]) / _) (by simpa [eb, mul_assoc] using this)
theorem v1_in {m n : ℕ} (ma : a ^ m ∈ O) (mb : (g * b * g⁻¹) ^ n ∈ .zpowers a ⊔ O) : ‖m * n * conjugateDensity I O a b g‖ ≤ 1 := by
  have := normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (↥(.zpowers a ⊔ O) ⧸ O.subgroupOf _)
  have e := pairing_pow_eq_mul_sum_conjugateDensity h cr a b g (Subgroup.isOpen_mono le_sup_right cr.1) le_sup_right (m := 1) (Subgroup.mem_sup_left (by simp)) mb
  rw [Finset.sum_congr rfl (g := fun _ => conjugateDensity I O a b g) fun q _ => by
    obtain ⟨o, w, _, ⟨i, rfl⟩, s⟩ := (Subgroup.normal_mul O _).le ((sup_comm _ O).le (inv_mem q.out.2))
    exact (congrArg _ (by rw [← mul_assoc]; exact congrArg (· * g) s.symm)).trans (conjugateDensity_invariant_of_hasMultiplier_one h cr a b g (k := 1) (q := a ^ i) (by simpa using hasMultiplier_conj_one (1 : Y.Q)) (by simp [(Commute.refl a).zpow_left i |>.eq]) rfl w), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at e
  obtain ⟨d, rfl⟩ : O.relIndex (.zpowers a ⊔ O) ∣ m := by
    rw [Subgroup.relIndex_sup_right, ← congrArg (Subgroup.relIndex · _) (QuotientGroup.ker_mk' O), Subgroup.relIndex_ker, MonoidHom.map_zpowers, Nat.card_zpowers]
    exact orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff _).2 ma)
  convert (d * I (.zpowers a ⊔ O) (a ^ 1) ((g * b * g⁻¹) ^ n)).2 using 2
  push_cast
  rw [e, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index]
  push_cast
  ring
end ProPGrothendieck.SO.U
