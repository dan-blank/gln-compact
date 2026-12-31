import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (D : Derivation (Qb p) F F)
include hv
theorem c2_tr {a b c : F} {r : ℝ} (x : v (a - b) ≤ r) (y : v (b - c) ≤ r) : v (a - c) ≤ r := sub_add_sub_cancel a b c ▸ st_le hv x y
theorem c2_ad {a b c d : F} {r : ℝ} (x : v (a - b) ≤ r) (y : v (c - d) ≤ r) : v (a + c - (b + d)) ≤ r := by rw [add_sub_add_comm]; exact st_le hv x y
theorem val_mul_sub_mul_le {a b c d : F} {r : ℝ} (x : v (a - b) ≤ r) (y : v (c - d) ≤ r) (h : v a ≤ 1) (h' : v d ≤ 1) : v (a * c - b * d) ≤ r := by
  rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]; exact st_le hv (st_mul h y) (st_mul h' x)
theorem c2_le {a b : F} {r : ℝ} (x : v (a - b) ≤ r) (r1 : r ≤ 1) (h : v a ≤ 1) : v b ≤ 1 := by
  have := abv_sub_le_of_le hv h (x.trans r1); rwa [sub_sub_cancel] at this
theorem c2_fr {L L' : IntermediateField (Qb p) F} {μ μ' u : F} {r : ℝ} (r1 : r ≤ 1) (rp : v p ≤ r) (le : L ≤ L') (hL : ∀ a ∈ L, v (D a / μ) ≤ v a) (hL' : ∀ a ∈ L', v (D a / μ') ≤ v a)
    (m0 : μ ≠ 0) (m1 : μ' ≠ 0) (m2 : v (p * μ') = v μ) (m3 : v (p * μ' / μ - 1) ≤ r) (u1 : u ∈ L') (u2 : v u ≤ 1) (u3 : u ^ p ∈ L) (u4 : D u = μ' * u)
    {a a' : F} (b : Fin p → L) (e : a = ∑ i, (b i).1 * (u - 1) ^ i.1) (hb : ∀ i, v (b i) ≤ 1) (h : a' ∈ L) (h' : v (a ^ p - a') ≤ r) : v ((D a / μ') ^ p - D a' / μ) ≤ r := by
  have r0 : 0 ≤ r := (v.nonneg _).trans rp
  have p0 := hp.1.ne_zero
  have fb : ∀ a b, v a ≤ 1 → v b ≤ 1 → v ((a + b) ^ p - (a ^ p + b ^ p)) ≤ r := fun a b h h' => (st_bin hv h h').trans ((mul_le_of_le_one_right (v.nonneg _) h').trans rp)
  let S : Subsemiring F :=
    { carrier := {a | a ∈ L' ∧ v a ≤ 1 ∧ ∃ A ∈ L, v (a ^ p - A) ≤ r ∧ v ((D a / μ') ^ p - D A / μ) ≤ r}
      zero_mem' := ⟨zero_mem _, by simp, 0, zero_mem _, by simpa [p0] using r0⟩
      one_mem' := ⟨one_mem _, by simp, 1, one_mem _, by simpa [p0] using r0⟩
      add_mem' := by
        rintro a b ⟨a1, a2, A, a3, a4, a5⟩ ⟨b1, b2, B, b3, b4, b5⟩
        refine ⟨add_mem a1 b1, st_le hv a2 b2, A + B, add_mem a3 b3, c2_tr hv (fb _ _ a2 b2) (c2_ad hv a4 b4), ?_⟩
        rw [map_add, map_add, add_div, add_div]
        exact c2_tr hv (fb _ _ ((hL' a a1).trans a2) ((hL' b b1).trans b2)) (c2_ad hv a5 b5)
      mul_mem' := by
        rintro a b ⟨a1, a2, A, a3, a4, a5⟩ ⟨b1, b2, B, b3, b4, b5⟩
        have a6 := c2_le hv a4 r1 (st_p1 a2 p)
        have b6 := c2_le hv b4 r1 (st_p1 b2 p)
        refine ⟨mul_mem a1 b1, st_mul a2 b2, A * B, mul_mem a3 b3, by rw [mul_pow]; exact val_mul_sub_mul_le hv a4 b4 (st_p1 a2 p) b6, ?_⟩
        simp only [D.leibniz, smul_eq_mul, add_div, mul_div_assoc]
        refine c2_tr hv (fb _ _ (st_mul a2 ((hL' b b1).trans b2)) (st_mul b2 ((hL' a a1).trans a2))) ?_
        rw [mul_pow, mul_pow]
        exact c2_ad hv (val_mul_sub_mul_le hv a4 b5 (st_p1 a2 p) ((hL B b3).trans b6)) (val_mul_sub_mul_le hv b4 a5 (st_p1 b2 p) ((hL A a3).trans a6)) }
  have k1 : ∀ a ∈ L, v a ≤ 1 → a ∈ S := fun a h h' => ⟨le h, h', a ^ p, pow_mem h p, by simpa using r0, abv_sub_le_of_le hv (by
      have : v (D a / μ') ≤ r := by
        rw [show D a / μ' = D a / μ * (μ / μ') by field_simp]
        refine st_mul ((hL a h).trans h') ?_
        rwa [map_div₀, ← m2, map_mul, mul_div_cancel_right₀ _ (v.pos m1).ne']
      rw [map_pow]
      exact (pow_le_of_le_one (v.nonneg _) (this.trans r1) p0).trans this) (by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_assoc, mul_comm]
      exact st_mul (st_mul (st_p1 h' _) ((hL a h).trans h')) rp)⟩
  have k2 : u ∈ S := ⟨u1, u2, u ^ p, u3, by simpa using r0, by
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, u4, mul_div_cancel_left₀ _ m1, mul_left_comm (u ^ (p - 1)), pow_sub_one_mul p0, v.map_sub,
      show p * (μ' * u ^ p) / μ - u ^ p = u ^ p * (p * μ' / μ - 1) by ring]
    exact st_mul (st_p1 u2 p) m3⟩
  obtain ⟨-, -, A, a3, a4, a5⟩ : a ∈ S := e ▸ sum_mem fun i _ => mul_mem (k1 _ (b i).2 (hb i)) (pow_mem (by
    rw [sub_eq_add_neg]; exact add_mem k2 (k1 _ (neg_mem (one_mem _)) (by simp))) _)
  refine c2_tr hv a5 ?_
  rw [← sub_div, ← map_sub]
  exact (hL _ (sub_mem a3 h)).trans (c2_tr hv ((v.map_sub _ _).trans_le a4) h')
def c2S (σ : RingAut F) (hσ : ∀ a, v (σ a) = v a) (μ ϖ : F) (h : v ϖ ≤ 1) : Subsemiring F where
  carrier := {a | v a ≤ 1 ∧ v (D a / μ) ≤ 1 ∧ v (σ a - a - ϖ * (D a / μ)) ≤ v ϖ ^ 2}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  one_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨st_le hv a1 b1, by rw [map_add, add_div]; exact st_le hv a2 b2, ?_⟩
    rw [map_add, map_add, add_div, mul_add, add_sub_add_comm]
    exact c2_ad hv a3 b3
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [Set.mem_ofPred_eq, D.leibniz, smul_eq_mul, add_div, mul_div_assoc]
    refine ⟨st_mul a1 b1, st_le hv (st_mul a1 b2) (st_mul b1 a2), ?_⟩
    rw [show σ (a * b) - a * b - ϖ * (a * (D b / μ) + b * (D a / μ)) = σ a * (σ b - b - ϖ * (D b / μ)) + (b + ϖ * (D b / μ)) * (σ a - a - ϖ * (D a / μ)) + D a / μ * (D b / μ * ϖ ^ 2) by
      rw [map_mul]; ring]
    exact st_le hv (st_le hv (st_mul ((hσ a).trans_le a1) b3) (st_mul (st_le hv b1 (st_mul h b2)) a3)) (st_mul a2 (st_mul b2 (v.map_pow _ _).le))
omit hv in
theorem exists_val_eq_norm_of_mem {L : IntermediateField (Qb p) F} {s a : F} (h : IsSmoothWithCoordinate v D L s) (ha : a ∈ L) (a0 : a ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ v a = ‖c‖ := by
  obtain ⟨N, ϖ, -, h, -, h'⟩ := h.2.1 {⟨a, ha⟩}
  obtain ⟨n, hn⟩ := (h' _ (h _ (Finset.mem_singleton_self _))).1 a0
  rw [← norm_zpow] at hn
  exact ⟨_, norm_pos_iff.1 (hn ▸ v.pos a0), hn⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q) (m : T.KK) (u : ℕ → T.KK)
structure c2H : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
  iv : ∀ d a, v (T.af d a) = v a
  sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) x
  dx : D x = 1
  lg : TowerFunctionCondition T v D m
  ld : IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1
  t1 : τ T₀ = ofAdd 1
  hu : ∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1
variable {T v D x ζ τ T₀ m u}
variable (H : c2H T v D x ζ τ T₀ m u)
include H
end
end ProPGrothendieck.CurveTowers.C
