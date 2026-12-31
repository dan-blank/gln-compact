import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part17
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ ϱ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q} {m : T.KK} {u : ℕ → T.KK} {R : ℝ}
  (H : d2H T v D x ζ ϱ τ T₀ m u R)
include H
theorem abs_iterate_levelDifferentialForm_pow_sub_le {ρ : ℝ} (ρ0 : 0 < ρ) (ky : ∀ k M (l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p]), Continuous l → ∃ y, Km T ζ l M y) {e : ℕ → Y.Q → ℤ_[p]} (nc : IsNormCompatibleFamily τ T₀ e) (k : ℕ) {Φ Φ' : T.KK}
    (f1 : Φ ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (f2 : Φ' ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1))) (l1 : IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (Φ * levelDifferentialForm T D ϱ m u k) ρ) (l2 : IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ (k + 1)) (e (k + 1)) (Φ' * levelDifferentialForm T D ϱ m u (k + 1)) 1) :
    v Φ' ≤ 1 ∧ ∃ ε, v ε < ρ ∧ ∀ r ≤ 1, R ≤ r → v (p * ϱ (k + 1) • levelDifferentialForm T D ϱ m u (k + 1) / ϱ k • levelDifferentialForm T D ϱ m u k - 1) ≤ r → v (ε / levelDifferentialForm T D ϱ m u k) ≤ r → ∀ n,
      v ((fun a => D a / levelDifferentialForm T D ϱ m u (k + 1))^[n] Φ' ^ p - (fun a => D a / levelDifferentialForm T D ϱ m u k)^[n] Φ) ≤ r := by
  obtain ⟨l, c1, l1⟩ := l1
  obtain ⟨l', c2, l2⟩ := l2
  obtain ⟨M, ⟨a1, a2⟩, a3, a4⟩ := ((l1.2.and l2.2).and ((g2_ev (absoluteValue_prime_lt_one H) (levelDifferentialForm T D ϱ m u (k + 1))).and (((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) (absoluteValue_prime_lt_one H)).mul_const (v (levelDifferentialForm T D ϱ m u (k + 1)))).eventually (gt_mem_nhds (by rwa [zero_mul]))))).exists
  obtain ⟨y', hy'⟩ := ky k M _ l1.1
  obtain ⟨y, hy, y1⟩ := d2_sc H (ky _ M _ l2.1).choose_spec
  have fL := pow_prime_pow_mem_fixedField H hy
  obtain ⟨w, hN, hw⟩ : ∃ w, Km T ζ (l.comp (Subgroup.inclusion (levelSubgroup_succ_le k))) M w ∧ w ^ p ^ M = ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) (y ^ p ^ M) :=
    ⟨_, isLocalKummerRoot_prod_action H nc (fun d => by rw [MonoidHom.comp_apply, c1, Subgroup.coe_inclusion]) c2 hy, by rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm⟩
  have hL := d2_quo H hN (y' := y') ⟨hy'.1, fun d => by rw [MonoidHom.comp_apply, ← hy'.2, Subgroup.coe_inclusion]⟩
  obtain ⟨NL, n1, n2⟩ := prod_action_mem_fixed_near_pow H fL (pow_ne_zero _ hy.1) y1.le hw
  rw [y1, one_pow] at n2
  have e1 := g2_dp D hN.1 (p ^ M)
  have h0 := div_ne_zero hN.1 hy'.1
  have e2 := derivation_mul_div_mul_eq_add D h0 hy'.1
  rw [div_mul_cancel₀ _ hy'.1] at e2
  rw [e2, Nat.cast_pow] at e1
  have e3 := g2_dp D hy.1 (p ^ M)
  replace a1 := a1 _ hy'
  replace a2 := a2 _ hy
  rw [mul_div_assoc] at a1
  rw [mul_div_assoc, ← Nat.cast_pow, ← e3] at a2
  clear e3 e2 hN hy hw
  generalize w / y' = h at hL h0 e1
  generalize y ^ p ^ M = f at y1 fL a2 n1
  generalize w ^ p ^ M = N at e1 NL n1 n2
  have f0 : f ≠ 0 := by rintro rfl; simp at y1
  have N0 : N ≠ 0 := by rintro rfl; simp at n2
  have m0 := d2_m0 H k
  have m1 := d2_m0 H (k + 1)
  have b1 := d2_v3 H k a2.le
  rw [sub_div, mul_div_cancel_right₀ _ m1, div_right_comm, div_eq_mul_inv] at b1
  have b2 := (d2_th H _ f fL).2.trans y1.le
  have b3 : v (D f / levelDifferentialForm T D ϱ m u (k + 1) * f⁻¹) ≤ 1 := st_mul b2 (by simp [y1])
  have b4 := c2_le H.hv b1 H.R1.le b3
  refine ⟨b4, D N / N - Φ * levelDifferentialForm T D ϱ m u k, ?_, fun r r1 r2 r3 r4 n => ?_⟩
  · rw [e1, mul_add, add_sub_assoc]
    refine st_lt H.hv ?_ a1
    rw [show p ^ M * (D h / h) = D h / levelDifferentialForm T D ϱ m u (k + 1) / h * (p ^ M * levelDifferentialForm T D ϱ m u (k + 1)) by field_simp]
    rw [map_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (abv_div_le_of_le_mul zero_le_one ((d2_th H _ h hL).2.trans_eq (one_mul _).symm))).trans_lt a4
  have rp := r2
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    rw [sub_div, mul_div_cancel_right₀ _ m0, div_right_comm, div_eq_mul_inv] at r4
    refine c2_tr H.hv ((st_pow H.hv b4 b3 p).trans ((v.map_sub _ _).trans_le (b1.trans rp))) (c2_tr H.hv ?_ r4)
    rw [mul_pow]
    refine val_mul_sub_mul_le H.hv (d2_f1 H k r1 rp r3 fL y1.le NL (n1.trans r2)) ?_ (st_p1 b2 p) (by simp [n2])
    rw [inv_pow, inv_sub_inv (pow_ne_zero _ f0) N0, map_div₀, map_mul, map_pow, y1, n2, one_pow, one_mul, div_one, v.map_sub]
    exact n1.trans r2
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact d2_f1 H k r1 rp r3 (iterate_derivation_div_mem_fixed_le H _ n f2).1 ((iterate_derivation_div_mem_fixed_le H _ n f2).2.trans b4) (iterate_derivation_div_mem_fixed_le H _ n f1).1 ih
end
theorem iterate_derivation_div_add_smul {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (μ ψ : F) (a c : k) (n : ℕ) : (fun a => D a / μ)^[n + 1] (algebraMap _ _ a + c • ψ) = c • (fun a => D a / μ)^[n + 1] ψ := by
  induction n with
  | zero => simp [smul_div_assoc]
  | succ n i => rw [Function.iterate_succ_apply', i, Function.iterate_succ_apply' _ (n + 1), D.map_smul, smul_div_assoc]
end ProPGrothendieck.CurveTowers.V.L
