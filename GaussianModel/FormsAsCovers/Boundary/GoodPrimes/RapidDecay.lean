import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Main
import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FiniteTubes
import GaussianModel.FormsAsCovers.SheafTests.SumOverPatches
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Set Filter
open FormsAsCovers.Tube (view)
variable {n N : ℕ} {P : Type}

variable [Divisors P] {S : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n]
  (K : Charts S c τ N) {b : ℝ} {f : ℤ → Lattices n N → ℝ} {B : S → ℝ}

def IsRapid (b : ℝ) (f : ℤ → Lattices n N → ℝ) : Prop := ∃ a ≥ (1 : ℝ), ∀ k : ℕ, ∃ C > 0, ∀ j z, f j z ≠ 0 →
  ∃ x ∈ frames n, span N x = z ∧ ∃ r > 0, IsRound x.1 (b ^ j) r ∧ r ^ k * |f j z| ≤ (C * a ^ j.natAbs) ^ 2

theorem IsRapid.decays (h : IsRapid b f) (hb : 1 < b) (d : ℕ) : ∃ a ≥ (1 : ℝ), ∃ C > 0, ∀ j, K.net.Decays (f j) (2 * d) ((C * a ^ j.natAbs) ^ 2) := by
  obtain ⟨M, decays⟩ := K.net_decays
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨C, hC, h⟩ := h (M * (2 * d))
  have := NeZero.pos n
  refine ⟨b ^ (M * d) * a, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb.le) ha, (2 * n) ^ (M * d) * C, by positivity,
    fun j => decays _ _ _ (by positivity) fun z ne => ?_⟩
  obtain ⟨x, m, e, r, hr, round, le⟩ := h j z ne
  have pow {i : ℤ} (l : i ≤ j.natAbs) : b ^ i ≤ b ^ j.natAbs := (zpow_le_zpow_right₀ hb.le l).trans_eq (zpow_natCast ..)
  have size : size x.1 ≤ n * (r * b ^ j.natAbs) := max_le (norm_le (by positivity) fun i j => by grw [(round i j).1, pow Int.le_natAbs])
    (norm_le (by positivity) fun i k => by grw [(round i k).2, div_eq_mul_inv, ← zpow_neg, pow (i := -j) (by omega)])
  have := size_pos x.1
  refine ⟨x, m, e, ?_⟩
  calc _ ≤ (2 * n) ^ (M * (2 * d)) * (b ^ j.natAbs) ^ (M * (2 * d)) * (r ^ (M * (2 * d)) * |f j z|) := by grw [size]; exact le_of_eq (by ring)
    _ ≤ _ := by grw [le]; exact le_of_eq (by ring)

end FormsAsCovers.Boundary.Good
