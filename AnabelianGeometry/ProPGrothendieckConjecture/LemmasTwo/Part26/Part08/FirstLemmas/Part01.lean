import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Topology
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {u : F}
def truncatedSeriesOperator (c : Qb p) (N : ℕ) (θ : Module.End (Qb p) F) (a : F) : F := ∑ n ∈ Finset.range N, ((c - 1) ^ n / n.factorial) • (descPochhammer ℤ n).aeval θ a
theorem rel_truncatedSeriesOperator (R : F → F → Prop) (c : Qb p) (N : ℕ) (θ : Module.End (Qb p) F) (r1 : ∀ (c : Qb p) a b, R a b → R (c • a) (c • b)) (r2 : ∀ a b a' b', R a b → R a' b' → R (a + a') (b + b'))
    (r3 : ∀ a b, R a b → R (θ a) (θ b)) {a b} (h : R a b) : R (truncatedSeriesOperator c N θ a) (truncatedSeriesOperator c N θ b) := by
  have k (n : ℕ) : R ((θ ^ n) a) ((θ ^ n) b) := by
    induction n with
    | zero => exact h
    | succ n i => rw [pow_succ']; exact r3 _ _ i
  have q (f : Polynomial ℤ) : R (f.aeval θ a) (f.aeval θ b) := by
    induction f using Polynomial.induction_on' with
    | add f g i j => rw [map_add]; exact r2 _ _ _ _ i j
    | monomial n z => simpa [Polynomial.aeval_monomial, Int.cast_smul_eq_zsmul] using r1 z _ _ (k n)
  unfold truncatedSeriesOperator
  induction N with
  | zero => simpa using r1 0 _ _ h
  | succ N i => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact r2 _ _ _ _ i (r1 _ _ _ (q _))
theorem rg_smul₂ (c : Qb p) {a : F} (h : HasNoPoleOverDisc p u a) : HasNoPoleOverDisc p u (c • a) := fun V d pl n l => by
  rw [Algebra.smul_def]; exact mul_mem (algebraMap_const_mem_place pl c) (h V d pl n l)
end
variable {X : Fr p} {ζ : ℕ → Qb p} {O : OpenSubgroup X.P} {τ : O.toSubgroup →* Multiplicative ℤ_[p]} {w : AbsoluteValue X.T.KK ℝ}
theorem tower_action_mul_apply (d d' : X.P) (z : X.T.KK) : X.T.af (d * d') z = X.T.af d (X.T.af d' z) := by rw [map_mul]; rfl
theorem tower_fixedField_antitone₂ {V W : Subgroup X.P} (h : V ≤ W) : fx (Qb p) X.T.af W ≤ fx (Qb p) X.T.af V := fun z m => (tower_mem_fixedField_iff X.T _ z).2 fun d o => (tower_mem_fixedField_iff X.T _ z).1 m d (h o)
theorem abs_truncatedSeriesOperator_sub_action_le (sm : InertiaFieldSmooth) (dp : LastStepIsDerivationSeries) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {y ξ} (g : LiesOverDiscBoundary p w y) (l : F.IsLeadApproximation X.T w X.D ζ τ ξ (w ξ)) :
    ∀ᶠ k in atTop, (∃ s : O.toSubgroup, s.1 ∈ X.TowerInertiaSet w ∧ (τ s).toAdd = p ^ k) ∧ ∀ ε > 0, ∀ᶠ N in atTop, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ω ∈ fx (Qb p) X.T.af O, ∀ θ : Module.End (Qb p) X.T.KK,
      F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω) → (∀ a, θ a = p ^ (k + 1) * X.D a / ω) → ∀ a, (∀ d : O.toSubgroup, d.1 ∈ X.TowerInertiaSet w → d ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + 1) → X.T.af d a = a) →
        ∀ s : O.toSubgroup, s.1 ∈ X.TowerInertiaSet w → (τ s).toAdd = p ^ k → w (truncatedSeriesOperator (ζ 1) N θ a - X.T.af s a) ≤ ε * w a := by
  obtain ⟨Y, ι, c, i, m, h⟩ := exists_local_inertia_pullbackTower O sm z g
  have gl {ω r} := leafData_pullbackTower (ξ := ω) (r := r) (V := ⊤) (e := τ) (e' := (τ.comp ι).comp (⊤ : Subgroup _).subtype) (fun d => ⟨(ι d).2, rfl⟩) h isOpen_univ
  obtain ⟨j, f, cf, su, e⟩ := exists_surjective_pow_eq_of_form_ne_zero h (gl l)
  obtain ⟨T, hT⟩ := su (ofAdd 1)
  have q (d) : (τ (ι d)).toAdd = p ^ j * (f d).toAdd := by
    rw [show τ (ι d) = f d ^ p ^ j from (DFunLike.congr_fun e d).symm, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
  have p0 : (p : X.T.KK) ≠ 0 := w.pos_iff.1 (val_prime_pos_and_lt_one g.1).1
  nth_rw 2 [← map_add_atTop_eq_nat j]
  rw [eventually_map]
  refine (val_descPochhammer_sum_sub_action_le h dp f T cf hT).mono fun k b => ?_
  have t1 : (τ (ι (T ^ p ^ k))).toAdd = p ^ (k + j) := by rw [q, map_pow, hT, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd]; push_cast; ring
  refine ⟨⟨_, (m _).2 ⟨_, rfl⟩, t1⟩, fun ε ε0 => (b ε ε0).mono fun N ⟨γ, γ0, b⟩ => ((eventually_le_nhds γ0).filter_mono nhdsWithin_le_nhds).mono fun γ' le ω o θ l t a fa s s1 s2 => ?_⟩
  have := b (ω / p ^ j) ((CurveTowers.T.L.section12_lemma19 _ _ _).2 fun d _ => ?_) θ (leafData_mono (leafData_div_prime_pow h (cf.comp continuous_subtype_val) j (ξ := ω) (r := γ' * w ω) ?_) ?_) (fun a => ?_) a ((CurveTowers.T.L.section12_lemma19 _ _ _).2 fun d o => ?_)
  · have k : X.T.af s a = X.T.af (ι (T ^ p ^ k)) a := by
      rw [← mul_inv_cancel_left (ι (T ^ p ^ k)) s, Subgroup.coe_mul, tower_action_mul_apply, fa _ ((m _).2 (mul_mem (inv_mem ⟨_, rfl⟩) ((m _).1 s1)))]
      exact mem_level_of_map_eq_one τ (toAdd.injective (by rw [map_mul, map_inv, toAdd_mul, toAdd_inv, t1, s2]; simp))
    rw [k]
    exact this
  · exact (tower_mem_fixedField_iff X.T _ _).1 (div_mem o (pow_mem (_root_.natCast_mem _ p) j)) _ (ι d).2
  · have := gl l
    rw [← e] at this
    exact this
  · rw [map_div₀, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right le (by positivity)
  · rw [t, div_div_eq_mul_div]; ring
  · refine fa _ ((m _).2 ⟨d, rfl⟩) ((mem_lv_iff_pow_dvd_toAdd τ).2 ?_)
    rw [q, add_right_comm, pow_add, mul_comm]
    exact mul_dvd_mul_left _ ((mem_lv_iff_pow_dvd_toAdd f).1 o)
theorem exists_finite_gs_orbit_representatives (h4 : H4) (sm : InertiaFieldSmooth) {u} (m : u ∈ fx (Qb p) X.T.af O) (t : Transcendental (Qb p) u) :
    ∃ S : Set (AbsoluteValue X.T.KK ℝ), S.Finite ∧ (∀ w ∈ S, LiesOverDiscBoundary p w u) ∧ ∀ w, LiesOverDiscBoundary p w u → ∃ w' ∈ S, ∃ o : O.toSubgroup, ∀ a, w a = w' (X.T.af o a) := by
  obtain ⟨S, s1, s2⟩ := exists_finset_liesOverDiscBoundary_eqOn h4 t (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T t) m (fg_fixedField_openSubgroup X O)
  have : Finite (X.P ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  refine ⟨Set.range (fun x : S × (X.P ⧸ O.toSubgroup) => comapRingAut x.1.1 (X.T.af x.2.out)) ∩ {w | LiesOverDiscBoundary p w u}, (Set.finite_range _).inter_of_left _, fun w o => o.2, fun w g => ?_⟩
  obtain ⟨v, v1, v2⟩ := s2 w g
  obtain ⟨-, -, -, -, -, k, -⟩ := sm p X v u (s1 v v1)
  obtain ⟨d, hd⟩ := k w (fun a o => v2 a (tower_fixedField_top_le X.T _ o)) g.1
  obtain ⟨o, e⟩ := QuotientGroup.mk_out_eq_mul O.toSubgroup d
  have q : comapRingAut v (X.T.af (d : X.P ⧸ O.toSubgroup).out) = comapRingAut w (X.T.af o) := by
    ext a; rw [comapRingAut_apply, comapRingAut_apply, e, tower_action_mul_apply, hd]
  refine ⟨_, ⟨⟨(⟨v, v1⟩, d), q⟩, liesOverDiscBoundary_comapRingAut (X.T.lin.1 _) (by rwa [(tower_mem_fixedField_iff X.T _ _).1 m _ o.2])⟩, o⁻¹, fun a => ?_⟩
  rw [comapRingAut_apply, ← tower_action_mul_apply]; simp
theorem denominators_key (sm : InertiaFieldSmooth) {E : O.toSubgroup → ℤ_[p]} {k} (ad : ∀ a ∈ CurveTowers.X.E.LevelSubgroupAt τ k, ∀ b ∈ CurveTowers.X.E.LevelSubgroupAt τ k, E (a * b) = E a + E b)
    (h : ∀ w y (d : O.toSubgroup), LiesOverDiscBoundary p w y → d.1 ∈ X.TowerInertiaSet w → τ d = 1 → (p : ℤ_[p]) ∣ E d) {y} (g : LiesOverDiscBoundary p w y) {s s' d : O.toSubgroup} (s1 : s'.1 ∈ X.TowerInertiaSet w) (s2 : τ s' = τ s)
    (d1 : d.1 ∈ X.TowerInertiaSet w) (d2 : d ∈ CurveTowers.X.E.LevelSubgroupAt τ k) (o) : (p : ℤ_[p]) ∣ E (s⁻¹ * (o⁻¹ * d * o) * s) - E (o⁻¹ * d * o) := by
  obtain ⟨I, e, -⟩ := sm p X w y g
  have m : (s'⁻¹ * d * s' * d⁻¹).1 ∈ X.TowerInertiaSet w := by
    rw [← e] at s1 d1 ⊢
    exact I.mul_mem (I.mul_mem (I.mul_mem (I.inv_mem s1) d1) s1) (I.inv_mem d1)
  have t : τ (o⁻¹ * (s'⁻¹ * d * s' * d⁻¹) * o) = 1 := by rw [character_inv_mul_mul_eq, map_mul, character_inv_mul_mul_eq, map_inv, mul_inv_cancel]
  have := h (comapRingAut w (X.T.af o)) (X.T.af o⁻¹ y) _ (liesOverDiscBoundary_comapRingAut (X.T.lin.1 _) (by rw [← tower_action_mul_apply]; simpa using g)) (fun a l => by
    rw [comapRingAut_apply, map_sub, ← tower_action_mul_apply, ← Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel_left, Subgroup.coe_mul, tower_action_mul_apply]
    exact m _ l) t
  rwa [show s⁻¹ * (o⁻¹ * d * o) * s = (o⁻¹ * s'⁻¹ * o * s)⁻¹ * (o⁻¹ * (s'⁻¹ * d * s' * d⁻¹) * o * (o⁻¹ * d * o)) * (o⁻¹ * s'⁻¹ * o * s) by group,
    additive_on_subgroup_conj_eq₂ ad (mem_level_of_map_eq_one τ (by rw [map_mul, character_inv_mul_mul_eq, map_inv, s2, inv_mul_cancel])) (mul_mem (mem_level_of_map_eq_one τ t) (conj_mem_level₄ τ o d2)), ad _ (mem_level_of_map_eq_one τ t) _ (conj_mem_level₄ τ o d2), add_sub_cancel_right]
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
