import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.FlatAtFinitePlaces

namespace FormsAsCovers.Summit.Hecke
open Grand Grand.Limit Grand.Chain Real Set FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField Filter Topology
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {ψ : ℝ → ℝ} [HasField n]

variable (c) in
def Fills (S : Set P) (U : P → ℝ) : Prop := ∃ M, ∀ ε > (0 : ℝ), ∃ s : Finset (Exponent n),
  (∀ φ ∈ s, SizeLE (fun p => (c p).val φ) M ∧ ∀ p ∈ S, (c p).val φ ≤ U p) ∧ ∀ p ∈ S, ∃ φ ∈ s, U p ≤ (c p).val φ + ε * majorant p

variable (k : IsChains c)
include k

theorem exists_finite : ∃ l, ∀ M > 0, ∃ C, ∀ S : Set (Exponent n), (∀ φ ∈ S, φ.gauge l ≤ M) → (∀ φ ∈ S, SizeLE (fun p => (c p).val φ) C) ∧
    ∀ ε > (0 : ℝ), ∃ s : Finset S, ∀ φ ∈ S, ∃ χ ∈ s, ∀ p, (c p).val φ ≤ (c p).val χ + ε * majorant p := by
  obtain ⟨j, C, bound⟩ := k.bound
  obtain ⟨i, -, ψ, sum, cube⟩ := Build.exists_cube n j
  obtain ⟨l, D, pos, le⟩ := Test.sobolev_le (Fin n) i
  refine ⟨l, fun M M0 => ⟨∑' m, D * M * |C| * Build.size j (ψ m), fun S small => ?_⟩⟩
  replace sum := sum.mul_left (D * M * |C|)
  have (φ : S) : ∃ a : ℕ → Metric.closedBall (0 : ℝ) 1, ∀ p, HasSum (fun m => a m * (D * M * (c p).val (ψ m))) ((c p).val φ) := by
    obtain ⟨a, one, s⟩ := cube ⟨(D * M)⁻¹ • φ.1, by
      rw [Build.size_smul, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]; exact (le _).trans (by gcongr; exact small _ φ.2)⟩
    refine ⟨fun m => ⟨a m, by simpa using one m⟩, fun p => ?_⟩
    convert (s (c p)).mul_left (D * M) using 1
    exacts [funext fun _ => mul_left_comm .., by simp; field_simp]
  choose a e using this
  have size (m p) : |D * M * (c p).val (ψ m)| ≤ D * M * |C| * Build.size j (ψ m) * majorant p := by
    have := majorant_pos p; have := Test.gauge_nonneg (ψ m).val j
    grw [abs_mul, abs_of_pos (mul_pos pos M0), Chain.val_apply, bound, ← Build.gauge_le_size, ← le_abs_self C]; linarith
  have one (x : Metric.closedBall (0 : ℝ) 1) : |x.1| ≤ 1 := mem_closedBall_zero_iff.1 x.2
  refine ⟨fun φ m p => (e ⟨φ, m⟩ p).norm_le_of_bounded (sum.hasSum.mul_right _) fun m => by grw [norm_eq_abs, abs_mul, one, one_mul, size], fun ε ε0 => ?_⟩
  let t (x y : ℕ → Metric.closedBall (0 : ℝ) 1) (m) := |(x m).1 - y m| * (D * M * |C| * Build.size j (ψ m))
  have b (x y m) : ‖t x y m‖ ≤ 2 * |D * M * abs C * Build.size j (ψ m)| := by unfold t; grw [norm_eq_abs, abs_mul, abs_abs, abs_sub, one, one, one_add_one_eq_two]
  have cont : Continuous fun x : _ × _ => ∑' m, t x.1 x.2 m := continuous_tsum (by fun_prop) (sum.abs.mul_left 2) fun _ _ => b ..
  obtain ⟨s, cover⟩ := (isClosed_closure (s := range a)).isCompact.elim_finite_subcover (fun φ => {x | ∑' m, t x (a φ) m < ε})
    (fun _ => isOpen_lt (cont.comp (.prodMk_left _)) continuous_const) fun x m => by
      obtain ⟨_, l, φ, rfl⟩ := mem_closure_iff.1 m _ (isOpen_lt (cont.comp (.prodMk_right x)) (continuous_const (y := ε))) (by simpa [t])
      exact mem_iUnion.2 ⟨φ, l⟩
  refine ⟨s, fun φ m => ?_⟩
  obtain ⟨χ, o, l⟩ := mem_iUnion₂.1 (cover (subset_closure (mem_range_self ⟨φ, m⟩)))
  refine ⟨χ, o, fun p => sub_le_iff_le_add'.1 <| (hasSum_le (fun m => ?_) ((e ⟨φ, m⟩ p).sub (e χ p))
    (((sum.abs.mul_left 2).of_norm_bounded (b _ _)).hasSum.mul_right _)).trans (mul_le_mul_of_nonneg_right l.le (majorant_pos p).le)⟩
  grw [← sub_mul, le_abs_self ((_ - _) * _), abs_mul, size, ← mul_assoc]

variable [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

end FormsAsCovers.Summit.Hecke
