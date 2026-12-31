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
