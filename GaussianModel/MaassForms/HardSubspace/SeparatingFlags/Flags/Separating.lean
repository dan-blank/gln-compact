import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Defs
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.FourthMoment
import GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PartialBitMatrices

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Scales Function Set Filter
variable {L : Lin} {N : ℕ} {c : ℝ}

section
variable [Ranked L]

theorem exists_regular {P : Class L} (h : NoExpanders P) : ∃ c > (0 : ℝ), ∀ (N J : ℕ) (g : Fin J → Bool → Mat (Bits (2 ^ N)) (Bits (2 ^ N))),
    ∃ y : SubspaceFlag₂ L (Bits (2 ^ N)), (∀ t, P (y t)) ∧ Scales.Bounded y ∧ Condition.Semistable y ∧ c * √2 ^ N ≤ exchangeDisplacement y univ ∧ Regular y 40 ∧
      ∀ j b, Scales.Lowers y (g j b) (3 * Real.log (2 * J)) := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun N J g => ?_⟩
  let r (i : ℕ) : Mat (Bits (2 ^ N)) _ := if i < 4 then unit (i % 2 = 1) (i / 2 = 1) else .pull (· ∘ blockSwap (2 ^ (i - 4)) (2 ^ (i - 4)))
  let s (i : ℕ) := if h : i / 2 < J then g ⟨_, h⟩ (i % 2 = 1) else 1
  obtain ⟨b, y, m, f⟩ := h ⟨2 ^ N, 2 * 2 ^ N + 8 + 4 * J, N.two_pow_pos, fun t => if t.1 % 2 = 0 then r (t / 2) else s (t / 2)⟩
  have u (i : ℕ) (l : i < 2 ^ N + 4) : Scales.Lowers y (r i) (4 * i + 1) := by
    refine Scales.Lowers.mono (l := Real.log (2 * (2 * i + 1))) ?_ (by grw [Real.log_le_sub_one_of_pos (by positivity)]; linarith)
    change SeparatingFlags₂.Lowers _ _ _; simpa using f.lowers ⟨2 * i, by dsimp only; omega⟩
  have v (i : ℕ) (l : i < 2 * J) : SeparatingFlags₂.Lowers (s i) y (Real.log (2 * (2 * i + 1 + 1))) := by
    simpa [show (2 * i + 1) / 2 = i by omega] using f.lowers ⟨2 * i + 1, by dsimp only; omega⟩
  have st : Condition.Semistable y := .of_unit (le_antisymm (by simpa using f.semistable ⊤) (by simpa using f.mean)) f.semistable
  have sc := GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 f.lawSupportedInIcc₂
  refine ⟨y, m, ⟨b + 1, top_unique (sc.1.ge.trans (y.antitone (by simp))), sc.2 _ (by simp)⟩, st, ?_, ⟨by simp, fun a b => ?_, fun i l => ?_⟩, fun j b => ?_⟩
  · have := f.norm.trans (norm_le_whole st)
    rw [show whole y = exchangeDisplacement y univ from (congrArg measureRootMeanSquare (ex_univ y)).symm] at this
    exact le_of_sq_le_sq (by rw [mul_pow, pow_right_comm]; simpa using this) (measureRootMeanSquare_nonneg _)
  · convert (u (a.toNat + 2 * b.toNat) (by linarith [a.toNat_le, b.toNat_le, N.two_pow_pos])).mono (m := 40) ?_ <;> cases a <;> cases b <;> norm_num [r]
  · convert (u (i + 4) (by have := i.lt_two_pow_self; omega)).mono ?_
    · simp [r]
    grw [← pow_succ', Real.log_pow, ← Real.log_two_gt_d9]; push_cast; linarith [i.cast_nonneg (α := ℝ)]
  · have l : 2 * j + b.toNat < 2 * J := by have := b.toNat_le; omega
    convert Scales.Lowers.mono (v _ l) ?_
    · cases b <;> simp [s, show (2 * j.1 + 1) / 2 = j by omega]
    rw [← Nat.cast_three, ← Real.log_pow]; gcongr; norm_cast; linarith [Nat.le_self_pow three_ne_zero J]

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
