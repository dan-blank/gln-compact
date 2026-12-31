import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Defs
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.FourthMoment
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PartialBitMatrices

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Scales Function Set Filter
variable {L : Lin} {N : ℕ} {c : ℝ}

section
variable [Ranked L]

variable {y : SubspaceFlag₂ L (Bits (2 ^ (N + 1)))}

theorem Regular.disp_block_le_sqrt (r : Regular y 40) {k : ℕ} (l : k ≤ 2 ^ N) : exchangeDisplacement y (block 0 k) ≤ 5000 * √k := by
  obtain rfl | p := eq_or_ne k 0
  · rw [show block 0 0 = (∅ : Set (Fin (2 ^ (N + 1)))) by grind, disp_empty_eq_zero]; simp
  have a := Nat.pow_log_le_self 2 p
  have b := Nat.lt_pow_succ_log_self one_lt_two k
  have : √2 ^ Nat.log 2 k ≤ √k := Real.le_sqrt_of_sq_le (by rw [pow_right_comm, Real.sq_sqrt zero_le_two]; exact mod_cast a)
  grw [disp_le_two_mul_of_subset y (T := block 0 (2 ^ (Nat.log 2 k + 1))) (by grind), r.upper (by omega), pow_succ, this, Real.sqrt_two_lt_three_halves]
  linarith [Real.sqrt_nonneg k]

def lastBitsEmbedding (N : ℕ) : Fin (2 ^ N) ↪ Fin (2 ^ (N + 1)) := ⟨fun a => ⟨2 ^ N + a, by omega⟩, fun _ _ => by grind⟩

@[grind =] theorem val_eq_two_pow_add (a) : (lastBitsEmbedding N a).1 = 2 ^ N + a := rfl

theorem Regular.le_disp_range_add_of_regular (r : Regular y 40) (h : c * √2 ^ (N + 1) ≤ exchangeDisplacement y univ) : c * √2 ^ N ≤ exchangeDisplacement y (range (lastBitsEmbedding N)) + 160 * (N + 1) := by
  have a := disp_block_le_add_sum_halves y N.le_succ le_rfl
  have b := disp_le_add_rms_gap y (y.map (push (blockSwap (2 ^ N) (2 ^ N)))) (block 0 (2 ^ N))
  have e := (r.close (Nat.pow_lt_pow_succ one_lt_two)).rms_gap_le
  rw [show block 0 (2 ^ N.succ) = (univ : Set (Fin (2 ^ (N + 1)))) by grind, Nat.Ico_succ_singleton, Finset.sum_singleton, ← mul_div_assoc, ← add_div, halves] at a
  replace a := (le_div_iff₀ (by positivity)).1 (((le_div_iff₀ (by positivity)).2 h).trans a)
  rw [exchangeDisplacement.eq_1 (y.map _), ex_push, rootMeanSquare_comm y, show blockSwap (2 ^ N) (2 ^ N) ⁻¹' block 0 (2 ^ N) = range (lastBitsEmbedding N) from ?_] at b
  · linarith
  clear a b e h r; ext p
  exact ⟨fun m => ⟨⟨p - 2 ^ N, by omega⟩, Fin.ext (by grind [swapNat])⟩, by rintro ⟨a, rfl⟩; grind [swapNat]⟩

def places {k} (l : k ≤ 2 ^ N) : Fin k ⊕ Fin (2 ^ N) ↪ Fin (2 ^ (N + 1)) :=
  ⟨Sum.elim (Fin.castLE (by omega)) (lastBitsEmbedding N), (Fin.castLE_injective _).sumElim (lastBitsEmbedding N).injective fun a b => Fin.ne_of_val_ne (by rw [val_eq_two_pow_add, Fin.val_castLE]; omega)⟩

end

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
