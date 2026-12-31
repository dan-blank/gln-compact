import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
abbrev cmf (A : Type) [CommRing A] (n : ℕ) : A[X] := (X ^ (n + 2) - X) ^ 2 - 4
section
variable {k : Type} [Field k]
theorem cm_exp {p : ℕ} [hp : Fact p.Prime] [CharP k p] (N : Subfield k) {y : k} (hy : y ∈ N) : ∃ M : Subfield k, y ∈ M ∧ (∀ b ∈ N, b ^ p ∈ M) ∧ ∀ a ∈ M, ∃ b : Fin p → N, a = ∑ i, y ^ i.1 * (b i).1 ^ p := by
  let P := N.map (frobenius k p)
  let q : P[X] := X ^ p - C ⟨y ^ p, y, hy, rfl⟩
  have mo : q.Monic := monic_X_pow_sub_C _ hp.out.ne_zero
  have r : aeval y q = 0 := by simp only [q, map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  refine ⟨P⟮y⟯.toSubfield, mem_adjoin_simple_self _ _, fun b m => P⟮y⟯.algebraMap_mem ⟨_, b, m, rfl⟩, fun a m => ?_⟩
  obtain ⟨g, rfl⟩ : a ∈ (aeval (R := P) y).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← adjoin_simple_toSubalgebra_of_isAlgebraic ⟨q, mo.ne_zero, r⟩]; exact m
  choose b b1 b2 using fun i => ((g %ₘ q).coeff i).2
  refine ⟨fun i => ⟨b i, b1 i⟩, ?_⟩
  have l : (g %ₘ q).natDegree < p := (natDegree_modByMonic_lt g mo fun o => by simp [o] at r).trans_eq natDegree_X_pow_sub_C
  show aeval y g = _
  rw [← aeval_modByMonic_eq_self_of_root r, aeval_eq_sum_range' l, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; exact congrArg (· * y ^ i.1) (b2 i).symm
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_prime_lt_one_algClosure : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem cm_fin (A : Finset (Qb p)) : ∃ (S : Subfield (Qb p)) (ϖ : Qb p), (A : Set (Qb p)) ⊆ S ∧ ϖ ∈ S ∧ ∀ c ∈ S, (c ≠ 0 → ∃ n : ℤ, ‖c‖ = ‖ϖ‖ ^ n) ∧ (‖c‖ ≤ 1 → ∃ i j, i < j ∧ ‖c ^ p ^ i - c ^ p ^ j‖ < 1) := by
  let S := adjoin ℚ_[p] (A : Set (Qb p))
  have : FiniteDimensional ℚ_[p] S := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ_[p] S.toSubmodule := this
  have : ProperSpace S.toSubmodule := FiniteDimensional.proper ℚ_[p] _
  have cp := isCompact_closedBall (0 : S.toSubmodule) 1
  obtain ⟨ϖ, h1, h2⟩ := (cp.of_isClosed_subset (IsUltrametricDist.isClosed_ball 0 1) Metric.ball_subset_closedBall).exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  replace h1 : ‖ϖ.1‖ < 1 := mem_ball_zero_iff.1 h1
  replace h2 : ∀ c ∈ S, ‖c‖ < 1 → ‖c‖ ≤ ‖ϖ.1‖ := fun c m l => h2 (a := ⟨c, m⟩) (mem_ball_zero_iff.2 l)
  have h0 : 0 < ‖ϖ.1‖ := lt_of_lt_of_le (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)) (h2 _ (S.natCast_mem p) norm_prime_lt_one_algClosure)
  refine ⟨S.toSubfield, ϖ, subset_adjoin _ _, ϖ.2, fun c m => ⟨fun c0 => ?_, fun l => ?_⟩⟩
  · obtain ⟨n, n1, n2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 c0) ((one_lt_inv₀ h0).2 h1)
    refine ⟨-(n + 1), ?_⟩
    rw [inv_zpow'] at n1 n2
    refine n2.eq_of_not_lt fun l => n1.not_ge ?_
    have := h2 (c / ϖ.1 ^ (-(n + 1))) (div_mem m (zpow_mem (show ϖ.1 ∈ S from ϖ.2) _)) (by rwa [norm_div, norm_zpow, div_lt_one (zpow_pos h0 _)])
    rwa [norm_div, norm_zpow, div_le_iff₀ (zpow_pos h0 _), ← zpow_one_add₀ h0.ne', show 1 + -(n + 1) = -n by ring] at this
  · obtain ⟨b, -, φ, h, t⟩ := cp.tendsto_subseq (x := fun i => ⟨c ^ p ^ i, show _ ∈ S from pow_mem m _⟩) fun i => mem_closedBall_zero_iff.2 (by rw [Submodule.coe_norm, norm_pow]; exact pow_le_one₀ (norm_nonneg _) l)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 t.cauchySeq 1 one_pos
    exact ⟨φ N, φ (N + 1), h N.lt_succ_self, by simpa [Subtype.dist_eq, dist_eq_norm] using hN N le_rfl (N + 1) N.le_succ⟩
theorem cm_abs {F : Type} [Field F] [Algebra (Qb p) F] {x : F} (t : Transcendental (Qb p) x) (al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F) : ∃ v : AbsoluteValue F ℝ, IsNonarchimedean v ∧ (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) ∧
    v x = 1 ∧ ∀ P : (Qb p)[X], v (aeval x P) < 1 → ∀ i, ‖P.coeff i‖ < 1 := by
  obtain ⟨⟨R, G⟩, h⟩ := MarkedExtensions₂.M.gaussPoints_holds (Qb p) F x t (unitBallValuationSubring₂ p)
  obtain ⟨h1, -, h2⟩ := h R G
  have ex : ∀ z, ∃ a, R.valuation z = R.valuation (algebraMap (Qb p) F a) := fun z => by
    by_cases o : z = 0
    · exact ⟨0, by simp [o]⟩
    obtain ⟨a, e⟩ := h2 z (al.1 z) o
    exact ⟨a⁻¹, by rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right (by rwa [← map_mul])⟩
  have le : ∀ a b : Qb p, R.valuation (algebraMap _ F a) ≤ R.valuation (algebraMap _ F b) ↔ ‖a‖ ≤ ‖b‖ := fun a b => by
    by_cases o : b = 0
    · simp [o]
    rw [← div_le_one (norm_pos_iff.2 o), ← norm_div, ← mem_unitBallValuationSubring_iff, ← G.1, ← R.valuation_le_one_iff, map_div₀, map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using o)]
  choose c hc using ex
  have l2 : ∀ a b, ‖c a‖ ≤ ‖c b‖ ↔ R.valuation a ≤ R.valuation b := fun a b => by rw [← le, ← hc, ← hc]
  have eq : ∀ z a, R.valuation z = R.valuation (algebraMap (Qb p) F a) → ‖c z‖ = ‖a‖ := fun z a e => le_antisymm ((le _ _).1 ((hc z).symm.trans e).le) ((le _ _).1 ((hc z).symm.trans e).ge)
  have na : ∀ a b, ‖c (a + b)‖ ≤ max ‖c a‖ ‖c b‖ := fun a b => by simp [l2]
  have o1 : ‖c 1‖ = 1 := (eq 1 1 (by simp)).trans norm_one
  refine ⟨⟨⟨fun z => ‖c z‖, fun a b => (eq _ (c a * c b) (by rw [map_mul, map_mul, map_mul, ← hc, ← hc])).trans (norm_mul _ _)⟩, fun _ => norm_nonneg _,
    fun z => by simpa using (congrArg (· = 0) (hc z)).symm.to_iff, fun a b => (na a b).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))⟩, na, fun a => eq _ a rfl,
    (eq x 1 (by simpa using G.2 0 (zero_mem _))).trans norm_one, fun P l i => (abvValuationSubring_valuation_lt_one_iff _ _).1 ((h1 P).2.1 (not_le.1 fun o => l.not_ge ?_) i)⟩
  exact o1.ge.trans ((l2 _ _).2 (by simpa using o))
end ProPGrothendieck.CurveTowers.M
