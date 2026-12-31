import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.GaloisGraph

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace Filter Topology
variable {p : ℕ} [Fact p.Prime]
attribute [local instance high] ratSMulPadicComplex ratModulePadicComplex
theorem tendsto_exp_difference_quotient (p2 : p ≠ 2) (l : ℂ_[p]) : Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (exp ((p : ℂ_[p]) ^ j * l) - 1)) atTop (𝓝 l) := by
  have := (hasFDerivAt_exp_zero_of_radius_pos (𝕂 := ℚ_[p]) (𝔸 := ℂ_[p]) (by simpa using ex_ball p2 (x := (0 : ℂ_[p])) (by simp))).lim l (c := fun j : ℕ => ((p : ℚ_[p]) ^ j)⁻¹) (l := atTop)
    (by simpa using tendsto_pow_atTop_atTop_of_one_lt (r := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  simpa [Algebra.smul_def] using this
theorem eventually_norm_prime_pow_mul_lt (l : ℂ_[p]) : ∀ᶠ j : ℕ in atTop, ‖(p : ℂ_[p]) ^ j * l‖ < (p : ℝ)⁻¹ :=
  (tendsto_prime_pow_zero.mul_const l).norm.eventually_lt_const (by simpa using (Fact.out : p.Prime).pos)
theorem exists_continuous_kummer_exponent_map (p2 : p ≠ 2) {ζ : ℕ → Qb p} (z : IsCompatibleRootsOfUnity₃ p ζ) {σ : padicAbsGaloisGroup p} (f : ∀ m, σ (ζ m) = ζ m) : ∃ (F : Submodule ℚ ℂ_[p]) (k : F →ₗ[ℚ] ℚ_[p]), IsClosed (F : Set ℂ_[p]) ∧ (∀ v, v ∈ F ↔ σ • v = v) ∧ Continuous k ∧
    ∀ v, ‖v‖ ≤ (p : ℝ)⁻¹ → σ • exp v = exp v → ∃ (h : v ∈ F) (a : ℤ_[p]), HasKummerExponent ζ σ (exp v) a ∧ k ⟨v, h⟩ = a := by
  have K := (kummerExponentsExist_holds p p2 p).2 ζ z σ
  have E := (ex_holds₂ p ℂ_[p] p2 norm_one.le).1
  have A {y : ℂ_[p]} (h : ‖y‖ ≤ (p : ℝ)⁻¹) : σ • exp y = exp (σ • y) := act_exp ex_holds₂ p2 norm_one.le norm_padicAbsGalois_smul σ h
  let F := LinearMap.eqLocus (galoisExtendCompletion σ).toAddMonoidHom.toRatLinearMap LinearMap.id
  have ex (v : F) (h : ‖v.1‖ ≤ (p : ℝ)⁻¹) := (K (exp v.1)).1 f (exp_unit ex_holds₂ p2 norm_one.le h).ne_zero ((A h).trans (congrArg exp v.2))
  let B : Submodule ℤ F := ⟨⟨⟨{v | ‖v.1‖ ≤ (p : ℝ)⁻¹}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, by simp⟩, fun n v h => (IsUltrametricDist.norm_zsmul_le v.1 n).trans h⟩
  choose κ hκ using fun v : B => (ex v.1 v.2).exists
  let κ' : B →+ ℚ_[p] := AddMonoidHom.mk' (fun v => κ v) fun a b => by
    rw [(ex _ (a + b).2).unique (hκ _) ((E _ _ a.2 b.2).2.2 (.all _ _) ▸ ((K _).2 _ _ (hκ a)).1 _ (hκ b))]; rfl
  obtain ⟨k, hk⟩ := (Module.Baer.of_divisible ℚ_[p]).extension_property_addMonoidHom B.subtype.toAddMonoidHom B.subtype_injective κ'
  have kb (v : B) : k v.1 = κ v := DFunLike.congr_fun hk v
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨F, k.toRatLinearMap, isClosed_eq (galoisExtendCompletion_continuous σ) continuous_id, fun _ => Iff.rfl, continuous_of_continuousAt_zero k (Metric.continuousAt_iff.2 fun ε hε => ?_), fun v h e => ?_⟩
  · obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨(p ^ (n + 1))⁻¹, by positivity, fun v hv => ?_⟩
    rw [dist_zero_right] at hv
    have b : v ∈ B := hv.le.trans (inv_anti₀ (by positivity) (le_self_pow₀ p1.le n.succ_ne_zero))
    rw [map_zero, dist_zero_right, kb ⟨v, b⟩]
    refine lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 (((K _).2 _ 0 (hκ ⟨v, b⟩)).2.2.1 rfl n ?_))) hn
    rw [exp_norm ex_holds₂ p2 norm_one.le b, ← le_div_iff₀ (by positivity), one_div]; exact hv.le
  · have fl : σ • v = v := sub_eq_zero.1 (norm_eq_zero.1 (by rw [← (E _ _ (by rwa [norm_padicAbsGalois_smul]) h).2.1, ← A h, e, sub_self, norm_zero]))
    exact ⟨fl, _, hκ ⟨⟨v, fl⟩, h⟩, kb ⟨⟨v, fl⟩, h⟩⟩
end ProPGrothendieck.CurvesOverTowers
