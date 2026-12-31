import GaussianModel.FormsAsCovers.Boundary.FormalLimit.HalvesOverlap
import GaussianModel.FormsAsCovers.Boundary.UnitHalves.SmallCell

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open Grand Grand.Limit Grand.𝔸 Set Filter Topology
variable {n : ℕ} [HasField n] {P : Type} [Divisors P] {S : Support P n} {c : P → Chain n} {w : ℝ} {x : Fin n → 𝔸} {φ : Test (Fin n) ℝ}

def bumps (x : Fin n → 𝔸) : Filter (Test (Fin n) ℝ) := (𝓝 x).smallSets.comap (Function.support ·) ⊓ 𝓟 {ψ | ∀ y, ψ y ∈ Icc 0 1}

structure IsAge (c : P → Chain n) (w : ℝ) (x : Fin n → 𝔸) (v : P → ℝ) : Prop where
  convex : IsConvex v
  le : ∃ Z, Small c Z ∧ ∀ᶠ ψ in bumps x, halves c w ψ ≤ (-v)⁺ + Z
  ge {φ : Test (Fin n) ℝ} : (∀ y, 0 ≤ φ y) → φ 0 = 0 → 0 < φ x →
    ∃ B > 0, ∀ᶠ ψ in bumps x, ∃ Z, Small c Z ∧ ∀ p, Z p < half (c p) w ψ → -v p ≤ B * half (c p) w φ + Z p

theorem IsAge.eventually {v τ} (h : IsAge c w x v) (units : HasUnits c) (hw : 0 < w) (dwell : Dwells c τ) (band : 0 ≤ τ) :
    ∀ᶠ w' in 𝓝[>] 0, ∀ φ : Test (Fin n) ℝ, (∀ y, 0 ≤ φ y) → φ 0 = 0 → 0 < φ x → ∃ B C : ℕ, ∀ᶠ ψ in bumps x, ∃ Z, Small c Z ∧
      halves c w ψ ≤ B • (halves c w' φ ⊓ earlyHalf c w' φ)⁺ + Z + (C • τ + v)⁺ := by
  filter_upwards [(narrow_cut units small_of_tiny hw).eventually_reparam_le_cutRadius_add units small_of_tiny, self_mem_nhdsWithin] with w' ⟨Y, pY, sY, later⟩ hw' φ pos z q
  obtain ⟨A, -, mass⟩ := exists_upto_le pos
  obtain ⟨C, Z, sZ, early⟩ := dwell w hw w' hw' φ pos
  obtain ⟨B, hB, ge⟩ := h.ge pos z q
  obtain ⟨W, sW, le⟩ := h.le
  refine ⟨⌈2 * B⌉₊, ⌈2 * B * |C|⌉₊, ?_⟩
  filter_upwards [ge, le] with ψ ⟨X, sX, ge⟩ le
  refine ⟨fun p => |W p| + 2 * (|X p| + B * (|A * Y p| + |Z p|)), sW.abs.add ((sX.abs.add (((sY.smul A).abs.add sZ.abs).smul B)).smul 2), fun p => ?_⟩
  have t : 0 ≤ τ p := band p
  have a : half (c p) w φ ≤ half (c p) w' φ + _ := mass (pY p) (later p)
  have b : half (c p) w φ ≤ earlyHalf c w' φ p + C * τ p + Z p := early p
  have le : half (c p) w ψ ≤ max (-v p) 0 + W p := le p
  change half (c p) w ψ ≤ ⌈2 * B⌉₊ • max (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0 + _ + max (⌈2 * B * |C|⌉₊ • τ p + v p) 0
  have m : half (c p) w φ ≤ max (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0 + |C| * τ p + (|A * Y p| + |Z p|) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) t
    have := mul_nonneg (abs_nonneg C) t
    generalize |C| * τ p = k at *; grind
  have o := le_max_right (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0
  generalize max (min (half (c p) w' φ) (earlyHalf c w' φ p)) 0 = k at *
  grw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.le_ceil, ← Nat.le_ceil]
  have := le_max_left (2 * B * |C| * τ p + v p) 0
  have := le_max_right (2 * B * |C| * τ p + v p) 0
  have := mul_le_mul_of_nonneg_left m hB.le
  have := mul_nonneg hB.le o
  have : 0 ≤ B * (|A * Y p| + |Z p|) := by positivity
  have := le_abs_self (X p)
  have := le_abs_self (W p)
  obtain l | l := le_or_gt (half (c p) w ψ) (X p)
  · linarith [abs_nonneg (X p), abs_nonneg (W p)]
  obtain e | e := max_choice (-v p) 0 <;> linarith [ge p l, abs_nonneg (X p)]

end FormsAsCovers.Boundary.Tower
