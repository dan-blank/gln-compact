import GaussianModel.AllRanks.Defs.Shtukas
import GaussianModel.AllRanks.Toric.Chow
import GaussianModel.AllRanks.Limit.ToricClasses.Places

noncomputable section
namespace Grand.Export
open Filter Topology Limit Limit.Build
open Chow (of)
variable {n : ℕ}

variable (n) in
theorem exists_majorant (k : ℕ) : ∀ᶠ s in atTop, ∀ K ≥ (1 : ℝ), ∃ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) ∧
    ∀ {c : Chain n} {m}, c.HasMajorant φ m → HasOrder s c ∧ K * maj s c ≤ m := by
  obtain ⟨l, -, ψ, sum, cube⟩ := Build.exists_cube n k
  filter_upwards [eventually_ge_atTop l] with s le C one
  have hC := one_pos.trans_le one
  refine ⟨fun i => C • ψ i, (sum.mul_left |C|).of_nonneg_of_le (fun _ => Test.gauge_nonneg ..) fun i => (gauge_le_size ..).trans_eq (size_smul ..), fun {c m} h => ?_⟩
  obtain ⟨o, b⟩ := hasOrder_and_majorant_le (k := l) (c := c) (M := m / C) fun φ s => let ⟨a, b, e⟩ := cube ⟨φ, s⟩; hasSum_le (fun i => (le_abs_self _).trans <| by
    simpa [abs_of_pos hC, hC.ne'] using mul_le_of_le_one_left (abs_nonneg (c.val (ψ i))) (b i)) (e c) (HasSum.div_const h C)
  exact (o.mono le).imp id fun l => (le_div_iff₀' hC).1 (l.trans b)

theorem eventually_abs_toric_le_mul_maj {D : Val (Exponent n) → ℝ} (a : IsToric D) (s) : ∀ᶠ K in atTop, ∀ c : Chain n, HasOrder s c → |D c.val| ≤ K * maj s c := by
  obtain ⟨t, h⟩ := a.exists_abs_le
  filter_upwards [eventually_ge_atTop (2 * ∑ φ ∈ t, size s φ)] with K l c o
  have := o.nonneg
  grw [h, ← l, mul_assoc, Finset.sum_mul]; gcongr; exact o.abs_le le_rfl

variable [HasField n]

def IsPositive (Y : Numbers (Exponent n) (2 * frank n)) (s : ℕ) : Prop :=
  ∀ K ≥ (1 : ℝ), ∃ C : ℝ, ∀ m, m = 2 * frank n - 1 → ∀ ε ≥ 0, ∀ (D) (Δ : Fin m → Val (Exponent n) → ℝ), IsToric D → (∀ j, IsPolytope (Δ j)) →
    (∀ c : Chain n, c.IsFixed → HasOrder s c → -(ε * maj s c) ≤ D c.val ∧ ∀ j, |Δ j c.val| ≤ K * maj s c) → -(C * ε) ≤ Y.num (of D * ∏ j, of (Δ j))

theorem isPositive {Y : Numbers (Exponent n) (2 * frank n)} (places : ∃ k, ∀ φ : ℕ → Exponent n, Summable (fun i => (φ i).gauge k) → Y.SeesChains φ) :
    ∀ᶠ s in atTop, IsPositive Y s := by
  obtain ⟨k, sees⟩ := places
  filter_upwards [exists_majorant n k] with s h K one
  obtain ⟨φ, sum, under⟩ := h K one
  refine (sees φ sum).imp fun C h => ?_
  rintro _ rfl ε z D Δ a p l
  refine le_of_tendsto (f := fun δ => -(C * δ)) (x := 𝓝[>] ε) (Continuous.continuousWithinAt (by fun_prop)) <|
    eventually_nhdsWithin_of_forall fun δ (k : ε < δ) => h δ D Δ (z.trans_lt k) a p fun c m f hm => ?_
  obtain ⟨o, u⟩ := under hm
  exact (l c f o).imp (le_trans (neg_le_neg (mul_le_mul k.le ((le_mul_of_one_le_left o.nonneg one).trans u) o.nonneg (z.trans k.le)))) fun b j => (b j).trans u

namespace IsPositive
variable {Y : Numbers (Exponent n) (2 * frank n)} {s : ℕ} (y : IsPositive Y s) {P H Z Z' : Val (Exponent n) → ℝ} (h : IsPolytope H)
include y h

theorem exists_le (p : IsPolytope P) : ∃ C > 0, ∀ ε ≥ 0, ∀ {D}, IsToric D → (∀ c : Chain n, c.IsFixed → HasOrder s c → -(ε * maj s c) ≤ D c.val) →
    -(C * ε) ≤ Y.num (of P * of D * of H ^ (2 * frank n - 2)) := by
  obtain ⟨K, one, u, v⟩ := ((eventually_ge_atTop 1).and ((eventually_abs_toric_le_mul_maj p.toric s).and (eventually_abs_toric_le_mul_maj h.toric s))).exists
  obtain ⟨C, y⟩ := y K one
  refine ⟨max C 1, by positivity, fun ε z D a l => ?_⟩
  grw [← le_max_left]
  simpa [Fin.prod_univ_succ, mul_left_comm, mul_assoc] using y (2 * frank n - 2 + 1) (by have := fieldRank_pos n; omega) ε z D (Fin.cons P fun _ => H) a
    (Fin.cases p fun _ => h) fun c f o => ⟨l c f o, Fin.cases (u c o) fun _ => v c o⟩

end IsPositive
end Grand.Export
