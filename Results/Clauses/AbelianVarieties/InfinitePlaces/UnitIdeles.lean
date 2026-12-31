import Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField IsDedekindDomain Filter Topology
open scoped ComplexConjugate

namespace UnitIdeleCharacters

lemma norm_le_one_of_pow (c : ℂ) (h : ∀ n : ℕ, ‖c ^ n - 1‖ < 1) : ‖c‖ ≤ 1 := by
  by_contra hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) (not_le.mp hc)
  have h1 : ‖c ^ n‖ ≤ ‖c ^ n - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (c ^ n - 1) 1
  have h2 := h n
  rw [norm_pow, norm_one] at h1
  linarith

def multiples : Filter ℤ where
  sets := {s | ∃ M : ℕ, 0 < M ∧ ∀ k : ℤ, (M : ℤ) * k ∈ s}
  univ_sets := ⟨1, one_pos, fun _ => trivial⟩
  sets_of_superset := fun ⟨M, hM, h⟩ hst => ⟨M, hM, fun k => hst (h k)⟩
  inter_sets := fun ⟨M, hM, h⟩ ⟨N, hN, h'⟩ => ⟨M * N, Nat.mul_pos hM hN, fun k =>
    ⟨by have := h (N * k); rwa [← mul_assoc, ← Nat.cast_mul] at this,
     by have := h' (M * k); rwa [← mul_assoc, ← Nat.cast_mul, mul_comm N M] at this⟩⟩

lemma mem_multiples {s : Set ℤ} : s ∈ multiples ↔ ∃ M : ℕ, 0 < M ∧ ∀ k : ℤ, (M : ℤ) * k ∈ s := Iff.rfl

lemma tendsto_neg_multiples : Tendsto (fun n : ℤ => -n) multiples multiples := by
  rintro s ⟨M, hM, h⟩
  exact ⟨M, hM, fun k => by have := h (-k); rwa [mul_neg] at this⟩

lemma valuation_zpow_sub_one {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (y : F) (hy : v y = 1) (k : ℤ) :
    v (y ^ k - 1) ≤ v (y - 1) := by
  have hnat : ∀ n : ℕ, v (y ^ n - 1) ≤ v (y - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : y ^ (n + 1) - 1 = y ^ n * (y - 1) + (y ^ n - 1) := by ring
      rw [h]
      refine v.map_add_le ?_ ih
      rw [map_mul, map_pow, hy, one_pow, one_mul]
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]; exact hnat n
  · have h : y ^ (-(n : ℤ)) - 1 = -((y ^ n)⁻¹ * (y ^ n - 1)) := by
      rw [zpow_neg, zpow_natCast]; field_simp; ring
    rw [h, Valuation.map_neg, map_mul, map_inv₀, map_pow, hy, one_pow, inv_one, one_mul]
    exact hnat n

variable {K : Type} [Field K] [NumberField K]

lemma exists_pow_close (w : Place K) (x : 𝓞 K) (hx : x ∉ w.asIdeal) (m : ℕ) :
    ∃ M : ℕ, 0 < M ∧ w.intValuation (x ^ M - 1) ≤ WithZero.exp (-(m : ℤ)) := by
  have : Finite (𝓞 K ⧸ w.asIdeal ^ m) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero m w.ne_bot)
  have key : ∀ a b : ℕ, a < b → Ideal.Quotient.mk (w.asIdeal ^ m) (x ^ a) = Ideal.Quotient.mk (w.asIdeal ^ m) (x ^ b) →
      ∃ M : ℕ, 0 < M ∧ w.intValuation (x ^ M - 1) ≤ WithZero.exp (-(m : ℤ)) := by
    intro a b hab h
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨M + 1, Nat.succ_pos _, ?_⟩
    have h1 := (w.intValuation_le_pow_iff_mem _ m).mpr (Ideal.Quotient.eq.mp h.symm)
    have h2 : x ^ (a + M + 1) - x ^ a = x ^ a * (x ^ (M + 1) - 1) := by ring
    rwa [h2, map_mul, map_pow, HeightOneSpectrum.intValuation_eq_one_iff.mpr hx, one_pow, one_mul] at h1
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => Ideal.Quotient.mk (w.asIdeal ^ m) (x ^ n)
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact key a b h' h
  · exact key b a h' h.symm

lemma valued_integer (w : Place K) (x : 𝓞 K) : Valued.v (algebraMap K (w.adicCompletion K) x) = w.intValuation x := by
  rw [← w.valuation_of_algebraMap (K := K) x]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (x : K)

lemma tendsto_zpow_local (w : Place K) (x : 𝓞 K) (hx : x ∉ w.asIdeal) :
    Tendsto (fun n : ℤ => algebraMap K (w.adicCompletion K) x ^ n) multiples (𝓝 1) := by
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  have h0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by simp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, WithZero.exp (-(m : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    refine ⟨(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)).natAbs + 1, ?_⟩
    rw [← WithZero.lt_log_iff_exp_lt h0]
    omega
  obtain ⟨M, hM, h⟩ := exists_pow_close w x hx m
  refine ⟨M, hM, fun k => hγ ?_⟩
  have h1 : Valued.v (algebraMap K (w.adicCompletion K) x ^ M) = 1 := by
    rw [map_pow, valued_integer, HeightOneSpectrum.intValuation_eq_one_iff.mpr hx, one_pow]
  have h2 : algebraMap K (w.adicCompletion K) x ^ M - 1 = algebraMap K (w.adicCompletion K) (x ^ M - 1 : 𝓞 K) := by
    simp
  simp only [Set.mem_ofPred_eq]
  rw [Valuation.restrict_lt_iff_lt_embedding, zpow_mul, zpow_natCast]
  refine (valuation_zpow_sub_one _ _ h1 k).trans_lt ?_
  rw [h2, valued_integer]
  exact h.trans_lt hm

lemma tendsto_finite {ι : Type} (l : Filter ι) (a : ι → FiniteAdeleRing (𝓞 K) K) (hint : ∀ i (w : Place K), a i w ∈ w.adicCompletionIntegers K)
    (h : ∀ w : Place K, Tendsto (fun i => a i w) l (𝓝 1)) : Tendsto a l (𝓝 1) := by
  have hc := (RestrictedProduct.isEmbedding_structureMap (R := fun w : Place K => w.adicCompletion K)
    (A := fun w : Place K => (w.adicCompletionIntegers K : Set (w.adicCompletion K))) (𝓕 := cofinite)).continuous
  have h1 : Tendsto (fun i (w : Place K) => (⟨a i w, hint i w⟩ : (w.adicCompletionIntegers K : Set (w.adicCompletion K)))) l
      (𝓝 fun w => ⟨1, one_mem (w.adicCompletionIntegers K)⟩) :=
    tendsto_pi_nhds.mpr fun w => tendsto_subtype_rng.mpr (h w)
  exact (hc.tendsto _).comp h1

def component (w : Place K) : AdeleRing (𝓞 K) K →* w.adicCompletion K where
  toFun a := a.2 w
  map_one' := rfl
  map_mul' _ _ := rfl

def infinity : AdeleRing (𝓞 K) K →* InfiniteAdeleRing K where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl

lemma tendsto_zpow_idele (x : 𝓞 K) (z : (AdeleRing (𝓞 K) K)ˣ) (h1 : z.val.1 = 1)
    (h2 : ∀ w : Place K, z.val.2 w = 1 ∨ (z.val.2 w = algebraMap K (w.adicCompletion K) x ∧ x ∉ w.asIdeal)) :
    Tendsto (fun n : ℤ => z ^ n) multiples (𝓝 1) := by
  have hw : ∀ (n : ℤ) (w : Place K), (z ^ n).val.2 w = z.val.2 w ^ n := fun n w =>
    map_zpow ((component w).comp (Units.coeHom _)) z n
  have hi : ∀ n : ℤ, (z ^ n).val.1 = 1 := by
    intro n
    have h3 : Units.map infinity z = 1 := Units.ext h1
    have h4 : Units.map infinity (z ^ n) = 1 := by rw [map_zpow, h3, one_zpow]
    exact congrArg Units.val h4
  have hfin : Tendsto (fun n : ℤ => (z ^ n).val.2) multiples (𝓝 1) := by
    refine tendsto_finite _ _ (fun n w => ?_) fun w => ?_
    · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hw, map_zpow₀]
      rcases h2 w with h | ⟨h, hx⟩
      · rw [h, map_one, one_zpow]
      · rw [h, valued_integer, HeightOneSpectrum.intValuation_eq_one_iff.mpr hx, one_zpow]
    · simp only [hw]
      rcases h2 w with h | ⟨h, hx⟩
      · simp only [h, one_zpow]; exact tendsto_const_nhds
      · simp only [h]; exact tendsto_zpow_local w x hx
  have hval : Tendsto (fun n : ℤ => (z ^ n).val) multiples (𝓝 1) := by
    have hinf : Tendsto (fun n : ℤ => (z ^ n).val.1) multiples (𝓝 1) := by
      simp only [hi]; exact tendsto_const_nhds
    exact hinf.prodMk_nhds hfin
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  have hinv : Tendsto (fun n : ℤ => MulOpposite.op ((z ^ n)⁻¹).val) multiples (𝓝 (MulOpposite.op 1)) := by
    refine (MulOpposite.continuous_op.tendsto _).comp ?_
    simpa only [Function.comp_def, zpow_neg] using hval.comp tendsto_neg_multiples
  exact hval.prodMk_nhds hinv

end UnitIdeleCharacters

open UnitIdeleCharacters

theorem no_small : St_no_small := by
  intro c h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h 1
  have h1 : ‖c‖ ≤ 1 := norm_le_one_of_pow c fun n => by simpa using h n
  have h2 : ‖c⁻¹‖ ≤ 1 := norm_le_one_of_pow c⁻¹ fun n => by simpa using h (-n)
  have hn : ‖c‖ = 1 := by
    rw [norm_inv] at h2
    exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.mpr hc0)).mp h2)
  have step : ∀ n : ℕ, (3 / 2 : ℝ) ^ n * ‖c - 1‖ ≤ ‖c ^ 2 ^ n - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hu : ‖c ^ 2 ^ n - 1‖ < 1 := by simpa only [zpow_natCast] using h (2 ^ n : ℕ)
      have hun : ‖c ^ 2 ^ n‖ = 1 := by rw [norm_pow, hn, one_pow]
      have hp := parallelogram_law_with_norm_mul ℝ (c ^ 2 ^ n) 1
      rw [hun, norm_one] at hp
      have h3 : (3 / 2 : ℝ) ≤ ‖c ^ 2 ^ n + 1‖ := by
        by_contra h4
        nlinarith [norm_nonneg (c ^ 2 ^ n + 1), norm_nonneg (c ^ 2 ^ n - 1)]
      have h5 : c ^ 2 ^ (n + 1) - 1 = (c ^ 2 ^ n + 1) * (c ^ 2 ^ n - 1) := by
        rw [pow_succ, pow_mul]; ring
      rw [h5, norm_mul, pow_succ]
      calc (3 / 2 : ℝ) ^ n * (3 / 2) * ‖c - 1‖ = 3 / 2 * ((3 / 2 : ℝ) ^ n * ‖c - 1‖) := by ring
        _ ≤ ‖c ^ 2 ^ n + 1‖ * ‖c ^ 2 ^ n - 1‖ := mul_le_mul h3 ih (by positivity) (norm_nonneg _)
  by_contra hc
  have hpos : 0 < ‖c - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (‖c - 1‖⁻¹) (show (1 : ℝ) < 3 / 2 by norm_num)
  have hu : ‖c ^ 2 ^ n - 1‖ < 1 := by simpa only [zpow_natCast] using h (2 ^ n : ℕ)
  have h6 := mul_lt_mul_of_pos_right hn' hpos
  rw [inv_mul_cancel₀ hpos.ne'] at h6
  linarith [step n]

theorem unit_ideles : St_unit_ideles := by
  intro K _ _ ω x z hω h1 h2
  have h3 : Tendsto (fun n : ℤ => ω (z ^ n)) multiples (𝓝 1) := by
    simpa only [Function.comp_def, map_one] using (hω.tendsto 1).comp (tendsto_zpow_idele x z h1 h2)
  obtain ⟨M, hM, h⟩ := mem_multiples.mp (h3 (Metric.ball_mem_nhds 1 one_pos))
  refine ⟨M, hM, no_small _ fun k => ?_⟩
  have h4 := h k
  rwa [Set.mem_preimage, mem_ball_iff_norm, map_zpow, zpow_mul, zpow_natCast] at h4

end MainClauses.AbelianCuspForms
