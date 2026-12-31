import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.FreeProPBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion Topology
variable {p : ℕ} [Fact p.Prime] {Y : rfG p} {n : ℕ} {l : Y.Q → ℂ_[p]} {z : ℂ_[p]} {ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q)}
theorem levelPoint_uniform_limit_series_expansion (hb : IsBoundedHom ⊤ l) {F : ℕ → ℂ_[p] → CharacterSpace₂ p ⊤ → ℂ_[p]} {φ : ℂ_[p] → CharacterSpace₂ p ⊤ → ℂ_[p]}
    (H : ∀ k, isAnalyticCharacterSum l n (F k)) {ε : ℕ → ℝ} (an : Antitone ε) (t : Tendsto ε atTop (nhds 0)) (B : ∀ k z ψ, IsExponentialOnLine l n z ψ → ‖F k z ψ - φ z ψ‖ ≤ ε k) :
    ∃ (I : Type) (_ : Fintype I) (A : I → (⊤ : Subgroup Y.Q)) (g : I → ℂ_[p]⟦X⟧), (∀ b, ∃ M, Bd (p ^ n) M (g b)) ∧ ∀ z ψ, IsExponentialOnLine l n z ψ → ‖z‖ < p ^ n → φ z ψ = ∑ b, ψ.1 (A b) * sv (g b) z := by
  have p0 : (0 : ℝ) < p ^ n := pow_pos (one_pos.trans rw_p1) n
  choose A a1 using fun b : Fin (Y.r + 1) → Fin (p ^ (n + 2)) => show ∃ u : (⊤ : Subgroup Y.Q), ∀ ψ : CharacterSpace₂ p (⊤ : Subgroup Y.Q), ψ.1 u = ∏ i, ψ.1 (Y.x i) ^ (b i : ℕ) from
    (exists_character_eq_inv_monomial (p := p) (O := ⊤) (x := Y.x) (fun _ => trivial) (b ·)).elim fun u e => ⟨u⁻¹, fun ψ => (eq_inv_of_mul_eq_one_left (cocycle_inv₂ ψ.2.1 u.2).1).trans (by rw [e _ ψ.2.1, inv_inv])⟩
  choose g bd e using fun k => isAnalyticCharacterSum_normal_form exponentialLogarithm_ec_holds Y.odd Y.r1 Y.fr hb (H k)
  obtain ⟨C, hC⟩ : ∃ C, C = ((p : ℝ) ^ (n + 2)) ^ (Y.r + 1) := ⟨_, rfl⟩
  have nr : ‖((p : ℂ_[p]) ^ n)⁻¹‖ = p ^ n := by rw [norm_inv, norm_pow, padicComplex_norm_prime₆, inv_pow, inv_inv]
  have c : ∀ b k j, k ≤ j → Bd (p ^ n) (C * ε k) (g k b - g j b) := fun b k j le => by
    obtain ⟨R, hR, N, w⟩ := boundedBeyondRadius_sub p0.le (bd k b) (bd j b)
    have := mp_max w (nr.trans_lt hR) fun y hy => norm_coeff_le_of_character_sum_le exponentialLogarithm_ec_holds Y.odd Y.r1 Y.fr hb (hy.trans nr.le) (fun b => sv (g k b - g j b) y) (M := ε k) (fun χ o => by
      have := SurfaceGroupOuterActions.A.padicComplex_norm_sub_le_of_le₂ (B k y χ o) ((B j y χ o).trans (an le))
      rw [sub_sub_sub_cancel_right, e k y χ o, e j y χ o, ← Finset.sum_sub_distrib] at this
      simpa only [seriesValue_sub o.1 (bd k _) (bd j _), mul_sub] using this) b
    rwa [nr, ← hC] at this
  have t' : Tendsto (fun k => C * ε k) atTop (nhds 0) := by simpa using t.const_mul C
  choose G hG using fun b i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => coeff i (g k b)) (fun k => C * ε k / (p ^ n) ^ i)
    (fun k j le => by rw [dist_eq_norm, ← map_sub, le_div_iff₀ (by positivity)]; exact c b k j le i) (by simpa using t'.div_const _))
  have d : ∀ b k, Bd (p ^ n) (C * ε k) (g k b - .mk (G b)) := fun b k i => by
    rw [map_sub, coeff_mk]
    exact le_of_tendsto (((hG b i).const_sub _).norm.mul_const _) ((eventually_ge_atTop k).mono fun j le => by simpa only [map_sub] using c b k j le i)
  have f : ∀ b, ∃ M, Bd (p ^ n) M (.mk (G b)) := fun b => by
    obtain ⟨R, hR, N, w⟩ := bd 0 b
    exact ⟨_, by simpa using series_bounded_sub p0.le (series_bounded_mono w p0.le hR.le (le_max_left N (C * ε 0))) (series_bounded_mono (d b 0) p0.le le_rfl (le_max_right _ _))⟩
  refine ⟨_, inferInstance, A, _, f, fun z ψ o hz => tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => B k z ψ o) t)) ?_⟩
  simp only [fun k => e k z ψ o, a1]
  refine tendsto_finsetSum _ fun b _ => (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t')).const_mul _
  rw [← seriesValue_sub le_rfl (boundedBeyondRadius_mono (bd k b) o.1) (overconvergent_of_bound (f b).choose_spec hz)]
  exact mp_le (d b k) o.1
variable (l n z ψ) in
def isLevelPointIdentityComponent : Prop := ‖z‖ ≤ p ^ n ∧ ∀ u, ‖l u‖ * p ^ (n + 2) ≤ 1 → ψ.1 u = exp (z * l u)
variable (l) in
abbrev identityComponentPoints : Type := {q : ℂ_[p] × CharacterSpace₂ p (⊤ : Subgroup Y.Q) // ∃ n, isLevelPointIdentityComponent n l q.1 q.2}
variable (hl : IsBoundedHom ⊤ l) {F : identityComponentPoints l → ℂ_[p]}
include hl
end ProPGrothendieck.HyperbolicCurves
