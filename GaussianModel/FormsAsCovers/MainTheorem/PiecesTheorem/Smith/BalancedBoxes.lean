import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.LayerWeights

noncomputable section

namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m : ℕ}
variable {M : B.Rep L} {b : ℝ} (U : Subgroup G)

def IsShape (φ : C(Z, ℝ)) : Prop := ∀ σ, φ σ ∈ Set.Icc 0 1 ∧ ∀ g ∈ U, φ (g • σ) = φ σ

variable (B) in
def IsAtomless : Prop := ∀ ε > 0, ∃ p : C(Z, ℝ), (∀ g ∈ U, ∀ σ, p (g • σ) = p σ) ∧ ∀ x, B.μ.real (p ⁻¹' Metric.closedBall x 1) ≤ ε

structure IsBoundedTestPair (g : ℝ → ℝ) (F : C(Z, ℝ)) : Prop where
  continuous : Continuous g
  zero : g 0 = 0
  mem (x) : g x ∈ Set.Icc 0 1
  le (σ) : |F σ| ≤ 1

namespace IsAtomless
variable {U} (h : B.IsAtomless U)
include h

local notation "⟪" g ", " F ", " φ "⟫" => integral B.μ fun σ => g (φ σ) * F σ

theorem exists_cut {φ : C(Z, ℝ)} (s : IsShape U φ) (l : b ∈ Set.Icc 0 (integral B.μ φ)) (pos : 0 < ε) : ∃ χ ψ : C(Z, ℝ), IsShape U χ ∧ IsShape U ψ ∧ integral B.μ χ = b ∧
    b + integral B.μ ψ ≤ integral B.μ φ ∧ ∀ g F, IsBoundedTestPair g F → |⟪g, F, φ⟫ - (⟪g, F, ψ⟫ + ⟪g, F, χ⟫)| ≤ ε := by
  obtain ⟨p, fix, thin⟩ := h ε pos
  have cont : Continuous fun x => integral B.μ fun σ => φ σ * clamp (x - p σ) :=
    continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ (Continuous.continuousOn (by fun_prop)) (by simp))
  have le σ := abs_le.1 (p.norm_coe_le_norm σ)
  obtain ⟨x, rfl⟩ := intermediate_value_univ (-‖p‖) (‖p‖ + 1) cont (show b ∈ _ by
    simpa [show ∀ σ, clamp (-‖p‖ - p σ) = 0 ∧ clamp (‖p‖ + 1 - p σ) = 1 from fun σ => by have := le σ; clear * - this; grind [clamp]] using l)
  have shape {u : ℝ → ℝ} (c) : IsShape U ⟨fun σ => φ σ * clamp (u (p σ)), c⟩ := fun σ =>
    ⟨unitInterval.mul_mem (s σ).1 (clamp_mem _), fun g m => by simp [(s σ).2 g m, fix g m]⟩
  refine ⟨_, _, shape (u := (x - ·)) (by fun_prop), shape (u := (· - x)) (by fun_prop), rfl, ?_, fun g F ⟨c, zero, mem, one⟩ => ?_⟩ <;> dsimp
  · rw [← integral_add (integrable (by fun_prop)) (integrable (by fun_prop))]
    exact integral_le fun σ => (mul_add ..).symm.trans_le (mul_le_of_le_one_right (s σ).1.1 (by clear * -; grind [clamp]))
  have meas := (Metric.isClosed_closedBall (x := x) (ε := 1)).preimage p.continuous |>.measurableSet
  rw [← integral_add (integrable (by fun_prop)) (integrable (by fun_prop)), ← integral_sub (integrable (by fun_prop)) (integrable (by fun_prop)), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const 1).indicator meas) (.of_forall fun σ => ?_)).trans ((integral_indicator_one meas).trans_le (thin x))
  classical
  grw [← add_mul, ← sub_mul, Real.norm_eq_abs, abs_mul, one, mul_one, Set.indicator_apply]
  simp only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq]
  have key (t : ℝ) (z : 0 ≤ t) : |g (φ σ) - (g (φ σ * clamp t) + g (φ σ * clamp (-t)))| ≤ if |t| ≤ 1 then 1 else 0 := by
    rw [show clamp (-t) = 0 by clear * - z; grind [clamp], mul_zero, zero, add_zero]; split
    · exact abs_sub_le_of_nonneg_of_le (mem _).1 (mem _).2 (mem _).1 (mem _).2
    next n => simp [show clamp t = 1 by clear * - z n; grind [clamp]]
  obtain z | z := le_total x (p σ)
  exacts [by simpa using key _ (sub_nonneg.2 z), by simpa [add_comm, abs_sub_comm x] using key _ (sub_nonneg.2 z)]

theorem exists_list (bp : 0 < b) (k : ℕ) {φ : C(Z, ℝ)} (s : IsShape U φ) (l : integral B.μ φ ≤ (k + 1) * b) (pos : 0 < ε) : ∃ l : List C(Z, ℝ), l.length ≤ k + 1 ∧
    (∀ ψ ∈ l, IsShape U ψ ∧ integral B.μ ψ ≤ b) ∧ ∀ g F, IsBoundedTestPair g F → |⟪g, F, φ⟫ - (l.map fun ψ : C(Z, ℝ) => ⟪g, F, ψ⟫).sum| ≤ ε := by
  induction k generalizing φ ε with
  | zero => exact ⟨[φ], le_rfl, by simpa [s] using l, by simp [pos.le]⟩
  | succ k ih =>
    obtain le | le := le_total (integral B.μ φ) b
    · exact ⟨[φ], by simp, by simpa [s], by simp [pos.le]⟩
    obtain ⟨χ, ψ, x, y, e, rest, near⟩ := h.exists_cut s ⟨bp.le, le⟩ (half_pos pos)
    obtain ⟨t, few, all, close⟩ := ih y (by push_cast at l; linarith) (half_pos pos)
    refine ⟨χ :: t, by simpa, List.forall_mem_cons.2 ⟨⟨x, e.le⟩, all⟩, fun g F p => ?_⟩
    rw [List.map_cons, List.sum_cons, abs_le]; constructor <;> linarith [abs_le.1 (near g F p), abs_le.1 (close g F p)]

theorem exists_family {φ : ℕ → C(Z, ℝ)} (s : ∀ j, IsShape U (φ j)) (bp : 0 < b) {n N : ℕ} (le : ∑ j ∈ range n, integral B.μ (φ j) ≤ (N - n) * b) (pos : 0 < ε) :
    ∃ ψ : ℕ → C(Z, ℝ), (∀ j, IsShape U (ψ j)) ∧ (∀ j, integral B.μ (ψ j) ≤ b) ∧ ∀ g F, IsBoundedTestPair g F → |∑ j ∈ range n, ⟪g, F, φ j⟫ - ∑ j ∈ range N, ⟪g, F, ψ j⟫| ≤ ε := by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt pos n
  have key (n : ℕ) : ∃ l : List C(Z, ℝ), (l.length - n) * b ≤ ∑ j ∈ range n, integral B.μ (φ j) ∧ (∀ ψ ∈ l, IsShape U ψ ∧ integral B.μ ψ ≤ b) ∧
      ∀ g F, IsBoundedTestPair g F → |∑ j ∈ range n, ⟪g, F, φ j⟫ - (l.map fun ψ : C(Z, ℝ) => ⟪g, F, ψ⟫).sum| ≤ n * η := by
    induction n with
    | zero => exact ⟨[], by simp⟩
    | succ n ih =>
      obtain ⟨l, few, all, near⟩ := ih
      obtain ⟨t, short, good, close⟩ := h.exists_list bp _ (s n) ((div_le_iff₀ bp).1 (Nat.lt_floor_add_one _).le) p
      refine ⟨l ++ t, ?_, List.forall_mem_append.2 ⟨all, good⟩, fun g F p => ?_⟩
      · have := (le_div_iff₀ bp).1 (Nat.floor_le (div_nonneg (integral_nonneg (μ := B.μ) (f := φ n) (s n · |>.1.1)) bp.le))
        grw [List.length_append, sum_range_succ, short]; push_cast; linarith
      grw [sum_range_succ, List.map_append, List.sum_append, add_sub_add_comm, abs_add_le, near g F p, close g F p]; push_cast; linarith
  obtain ⟨l, few, all, near⟩ := key n
  have good j : IsShape U (l.getD j 0) ∧ integral B.μ (l.getD j 0) ≤ b := by
    obtain i | i := lt_or_ge j l.length
    exacts [all _ (by simp [i]), by simp [i, IsShape, bp.le]]
  refine ⟨_, (good · |>.1), (good · |>.2), fun g F p => le_of_eq_of_le (congrArg (|_ - ·|) ?_) ((near g F p).trans small.le)⟩
  rw [← sum_subset (range_subset_range.2 (Nat.cast_le.1 ((sub_le_sub_iff_right _).1 (le_of_mul_le_mul_right (few.trans le) bp))))
    fun j _ n => by simp [not_lt.1 (mt mem_range.2 n), p.zero], sum_range, ← Fin.sum_univ_fun_getElem]
  simp

end IsAtomless

variable [ContinuousSMul G Z] [IsTopologicalGroup G] [CompactSpace U]

end FormsAsCovers.Summit.Prime.Banded
