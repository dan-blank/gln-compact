import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {U V : Subgroup Y.Q} {s : T.KK}
theorem eq_of_isSmoothWithCoordinate {L s'} (a : IsSmoothWithCoordinate v D L s) (b : IsSmoothWithCoordinate (p := p) v D L s') : v (D s) = v (D s') :=
  le_antisymm ((b.2.2.2.2 s a.1.1).2.trans (mul_le_of_le_one_left (v.nonneg _) a.1.2.1)) ((a.2.2.2.2 s' b.1.1).2.trans (mul_le_of_le_one_left (v.nonneg _) b.1.2.1))
theorem exists_inertia_step_val_af_sub_le (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {d} (hV : IsOpen (V : Set Y.Q)) (hn : d ∈ Subgroup.normalizer (V : Set Y.Q)) (hd : d ^ p ∈ V) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p)
    {y} (hy : y ∈ fx (Qb p) T.af V) (y0 : y ≠ 0) (e : T.af d y = ζ • y) (hs : IsSmoothWithCoordinate v D (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)) s) :
    (IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s ∧ ∃ z ∈ fx (Qb p) T.af V, v z ≤ 1 ∧ v (T.af d z - z) = 1) ∨ ∃ (η : ℝ) (z : _), ‖ζ - 1‖ < η ∧ η ≤ 1 ∧ IsSmoothWithCoordinate v D (fx (Qb p) T.af V) z ∧ v (D z) = v (D s) * η ^ (p - 1) / ‖(p : Qb p)‖ ∧
      (∀ a ∈ fx (Qb p) T.af V, v (T.af d a - a) * η ≤ ‖ζ - 1‖ * v a) ∧ v (T.af d z - z) * η = ‖ζ - 1‖ ∧ ∃ c ∈ DistinguishedElements T v, c⁻¹ * d ∈ V := by
  have s0 := s0_holds
  have nd := kummerNormalForm_of s0
  have st := st_of s0
  have l := norm_sub_one_pos_and_lt_one hζ
  have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
    rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
    refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
    exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc s ζ hs hζ (y ^ p)
    ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
  have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
  let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
  have m := div_mem hy ((hL g).1 hg).2
  have dz : ∀ c : Qb p, v (T.af d (c • (y / g - 1)) - c • (y / g - 1)) = ‖c‖ * (‖ζ - 1‖ * v (y / g)) := fun c => by
    rw [fieldAction_smul, map_sub (T.af d), e3, map_one, ← smul_sub, sub_sub_sub_cancel_right, abv_smul_eq_norm_mul hc, ← abv_smul_eq_norm_mul hc (ζ - 1), sub_smul, one_smul]
  have y1 : v (1 + η ^ p • G) = 1 → v (y / g) = 1 := fun o => (pow_eq_one_iff_of_nonneg (v.nonneg _) hp.1.ne_zero).1 (by rw [← v.map_pow, e2, o])
  have sm : ‖η‖ < 1 → v (y / g) = 1 := fun o => y1 ((abv_eq_of_abv_sub_lt₂ hv (by rw [add_sub_cancel_left, abv_smul_eq_norm_mul hc, norm_pow, v.map_one]; exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) o hp.1.ne_zero) vG)).trans v.map_one)
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · refine .inl ⟨e4 ▸ K.sl_of p T.KK v D _ Y.odd hv hc s ζ G (y / g) hs hζ hG vG e2, (ζ - 1)⁻¹ • (y / g - 1), SMulMemClass.smul_mem _ (sub_mem m (one_mem _)), by_contra fun o => ?_,
      by rw [dz, sm l.2, mul_one, norm_inv, inv_mul_cancel₀ l.1.ne']⟩
    rw [abv_smul_eq_norm_mul hc, norm_inv, inv_mul_le_iff₀ l.1, mul_one, not_le] at o
    have := congrArg (fun f => v (aeval (y / g) f)) (X_pow_sub_C_eq_prod hζ hp.1.pos (one_pow p))
    simp only [map_sub, map_pow (aeval (y / g)), aeval_X, aeval_C, map_one, map_prod, mul_one, e2, add_sub_cancel_left, abv_smul_eq_norm_mul hc, norm_pow] at this
    rw [Finset.prod_congr rfl fun i _ => abv_eq_of_abv_sub_lt₂ hv (b := y / g - 1) (by
      have := abv_pow_sub_pow_le_abv_sub hv (abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective (algebraMap _ T.KK).injective)).1.le v.map_one.le i
      rw [← hc, map_sub, map_one] at o
      rw [sub_sub_sub_cancel_left, v.map_sub, map_pow]
      exact (one_pow (M := T.KK) i ▸ this).trans_lt o), Finset.prod_const, Finset.card_range] at this
    exact (pow_lt_pow_left₀ o l.1.le hp.1.ne_zero).not_ge (this.ge.trans (mul_le_of_le_one_right (by positivity) vG))
  have η0 : 0 < ‖η‖ := l.1.trans h1
  have sG := ((s0 p T.KK v D _ Y.odd hv hc s hs).2 G hG).2.2 h3
  obtain ⟨a1, -, a3, a2⟩ := st p T.KK v D _ Y.odd hv hc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _ ⟨hζ, h1, h2, sG, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
  have p0 : ‖(p : Qb p)‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
  refine .inr ⟨_, _, h1, h2, a1, by rw [eq_of_isSmoothWithCoordinate T hs sG, a3, ← map_natCast (algebraMap (Qb p) _), hc]; field_simp, fun a o => (a2 a o).2.1, ?_, exists_inertial_inv_mul_mem T v hv V hV d fun a ha va => lt_of_mul_lt_mul_right (a := ‖η‖)
    ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) va).trans_lt (by rwa [one_mul]))) η0.le⟩
  rw [dz, h2.eq_or_lt.elim (fun o => y1 (le_antisymm (abv_add_le_of_le_of_le hv v.map_one.le (by rw [abv_smul_eq_norm_mul hc, norm_pow, o, one_pow, one_mul]; exact vG)) ((h3.2.2 _ (IntermediateField.algebraMap_mem _ (-η⁻¹))).trans_eq ?_))) sm, norm_inv]
  · field_simp
  rw [← one_mul (v _), ← one_pow p, ← o, ← norm_pow, ← abv_smul_eq_norm_mul hc, smul_sub, ← map_pow, (hp.1.odd_of_ne_two Y.odd).neg_pow, Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, ← mul_pow, mul_inv_cancel₀ (norm_pos_iff.1 η0)]
  simp [add_comm]
omit T in
theorem induction_zpowers_sup_open_subgroup (R : Subgroup Y.Q → Prop) (h0 : R U) (h : ∀ V ≤ U, ∀ d ∈ U, IsOpen (V : Set Y.Q) → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V → R (Subgroup.zpowers d ⊔ V) → R V) (le : V ≤ U) (hV : IsOpen (V : Set Y.Q)) : R V := by
  induction hn : V.index using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases le.eq_or_lt with rfl | hl
    · exact h0
    obtain ⟨d, dO, dV, dn, dp⟩ := ProPGrothendieck.CurveTowers.A.P.exists_mem_normalizer_pow_mem_of_lt Y U V hV hl
    have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
    exact h V le d dO hV dV dn dp (ih _ (hn ▸ Subgroup.index_strictAnti l) (sup_le (Subgroup.zpowers_le.2 dO) le) (Subgroup.isOpen_mono l.le hV) rfl)
variable (D) in
theorem exists_uniform_different_bound (le : V ≤ U) (hV : IsOpen (V : Set Y.Q)) : ∃ K ≥ 0, ∀ (w : AbsoluteValue T.KK ℝ) s, IsNonarchimedean w → (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) → IsSmoothWithCoordinate w D (fx (Qb p) T.af U) s →
    ∃ s', IsSmoothWithCoordinate w D (fx (Qb p) T.af V) s' ∧ w (D s') ≤ K * w (D s) := by
  refine induction_zpowers_sup_open_subgroup (fun V => ∃ K ≥ 0, ∀ (w : AbsoluteValue T.KK ℝ) s, IsNonarchimedean w → (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) → IsSmoothWithCoordinate w D (fx (Qb p) T.af U) s → ∃ s', IsSmoothWithCoordinate w D (fx (Qb p) T.af V) s' ∧ w (D s') ≤ K * w (D s))
    ⟨1, zero_le_one, fun w s _ _ o => ⟨s, o, (one_mul _).ge⟩⟩ (fun V _ d _ o a b c ⟨K, k0, k⟩ => ⟨K + K / ‖(p : Qb p)‖, by positivity, fun w s x y z => ?_⟩) le hV
  obtain ⟨ζ, hζ, u, u1, u2, u3⟩ := kummer_exists_primitiveRoot_eigenvector_af T o b c a
  obtain ⟨s', m, n⟩ := k w s x y z
  have := w.nonneg (D s)
  rcases exists_inertia_step_val_af_sub_le T x y o b c hζ u1 u2 u3 m with h | ⟨η, t, h1, h2, h3, h4, -⟩
  · exact ⟨s', h.1, n.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) this)⟩
  refine ⟨t, h3, h4.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left k0) this))⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (w.nonneg _) (pow_le_one₀ ((norm_nonneg _).trans h1.le) h2)).trans n) (norm_nonneg _)
end
end ProPGrothendieck.CurveTowers.W
