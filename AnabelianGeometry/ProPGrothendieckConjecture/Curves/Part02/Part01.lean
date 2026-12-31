import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part14
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative ProPGrothendieck.CurveTowers.F PadicInt ProPGrothendieck.SurfaceActionWeightCriterion Filter
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_characters_eq_prod_conj_level_succ {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) {T : Y.Q} (T1 : τ T = ofAdd 1) {η : Y.Q → ℤ_[p]} (hη : IsHom p ⊤ η)
    (o : SecondMomentModules.om p (tp Y.a) (tp Y.b) η (fun d => toAdd (τ d)) = 0) : ∃ e : ∀ k, CyclicTowerLevel τ k →* Multiplicative ℤ_[p], (∀ d, toAdd (e 0 d) = η d) ∧ ∀ k, Continuous (e k) ∧ ∀ (d : CyclicTowerLevel τ k) (d' : Fin p → CyclicTowerLevel τ (k + 1)),
      (∀ i, (d' i).1 = (T ^ (i * p ^ k))⁻¹ * d * T ^ (i * p ^ k)) → e k d = ∏ i, e (k + 1) (d' i) := by
  classical
  have S := isProPSurfaceGroup_surfaceSystem_top Y.sf
  have mem : ∀ k d, d ∈ CyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ toAdd (τ d) := fun k d => Ideal.mem_span_singleton
  have op : ∀ k, IsOpen (CyclicTowerLevel τ k : Set Y.Q) := fun k => by
    convert (FreeQuotientUniqueCurveFinGen.a2_op k).preimage (continuous_toAdd.comp c) using 1
    exact Set.ext (mem k)
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  obtain ⟨s, -, hs⟩ := exists_coords_eq_of_dual_homs p isOpen_univ π hπ he (Sum.elim (fun i => -η (tp Y.b i)) fun i => η (tp Y.a i))
  have ks : ∀ m, IsHom p ⊤ m → m s = SecondMomentModules.om p (tp Y.a) (tp Y.b) η m := fun m hm => by
    rw [u0_h2_rep p S hπ he hm s trivial, Fintype.sum_sum_type, SecondMomentModules.om, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, Sum.elim_inl, Sum.elim_inr]; ring
  choose h a b S' e using fun k => IR.exists_system_form_eq_index_mul (proP_su_group Y) S _ (op k)
  choose l hl kl using fun k => u0_h2_orthExists p (S' k) ((mem k s).2 ((ks _ (isHom_top_toAdd_of_continuous c)).trans o ▸ dvd_zero _))
  refine ⟨fun k => c1M (hl k), fun d => eqOn_of_pairing_eq (S' 0) (hl 0) (h2_hom_restrict p hη) (fun m hm => ?_) d d.2, fun k => ⟨continuous_ofAdd.comp (hl k).1.domRestrict, fun d d' q => ?_⟩⟩
  · have z : CyclicTowerLevel τ 0 = ⊤ := top_unique fun d _ => (mem 0 d).2 (by simp)
    rw [kl 0 m hm, e 0 _ _ hη (z ▸ hm), ks m (z ▸ hm), Subgroup.index_eq_one.2 z, Nat.cast_one, one_mul]
  have : (CyclicTowerLevel τ (k + 1)).Normal := Subgroup.normal_comap _
  have := (CyclicTowerLevel τ (k + 1)).quotient_finite_of_isOpen (op _)
  have := (CyclicTowerLevel τ (k + 1)).finiteIndex_of_finite_quotient
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have w : ∀ i : ℕ, toAdd (τ (T ^ (i * p ^ k))) = p ^ k * i := fun i => by simp [T1, mul_comm]
  let u : Fin p → CyclicTowerLevel τ k := fun i => ⟨T ^ (i * p ^ k), (mem _ _).2 ⟨_, w i⟩⟩
  have x : ∀ i (d : CyclicTowerLevel τ k) r, toAdd (τ d) = p ^ k * r → ((u i : _ ⧸ (CyclicTowerLevel τ (k + 1)).subgroupOf (CyclicTowerLevel τ k)) = d ↔ ((i : ℕ) : ZMod p) = toZMod r) := fun i d r y => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, toAdd_mul, toAdd_inv, w, y, ← mul_neg, ← mul_add, pow_succ, mul_dvd_mul_iff_left p0,
      ← FreeQuotientUniqueCurveFinGen.a2_z, map_add, map_neg, map_natCast, neg_add_eq_zero]
  have := c1_step S (fun d m => (mem _ _).2 ((pow_dvd_pow _ k.le_succ).trans ((mem _ _).1 m))) (op _) (S' k) (S' _) (e k) (e _) u ⟨fun i j y => by
      have := (x i _ _ (w j)).1 y
      rw [map_natCast, ZMod.natCast_eq_natCast_iff] at this
      exact Fin.ext (this.eq_of_lt_of_lt i.2 j.2), QuotientGroup.mk_surjective.forall.2 fun d => by
      obtain ⟨r, y⟩ := (mem _ _).1 d.2
      exact ⟨⟨_, ZMod.val_lt (toZMod r)⟩, (x _ d r y).2 (ZMod.natCast_zmod_val _)⟩⟩ (hl k) (hl _) (kl k) (kl _) d (by
      have := (d' ⟨0, hp.out.pos⟩).2
      rw [q] at this
      simpa using this)
  exact this.trans ((Finset.sum_congr rfl fun i _ => congrArg (l (k + 1)) (q i).symm).trans (toAdd_prod ..).symm)
end ProPGrothendieck.CurveTowers.C
