import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)} {s : ℂ}
  {f : M.G → GL (Fin n) (Fv F v) → ℂ}
theorem max_zpow {q : ℝ} (hq : 1 < q) (m : ℤ) : max (q ^ (-m)) (q ^ (-m))⁻¹ = q ^ |(m : ℝ)| := by
  rw [← _root_.zpow_neg, neg_neg, ← Real.rpow_intCast, ← Real.rpow_intCast, abs_eq_max_neg, max_comm]
  push_cast
  exact ((Real.strictMono_rpow_of_base_gt_one hq).monotone.map_max).symm
theorem slack_bad (v : Pl F) (hn : 1 ≤ n) (C : ℝ) (D : ℕ) : ∃ C', ∀ m : ℕ, |C| * (1 + m : ℝ) ^ D ≤
    C' * qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt D (one_lt_residueCard₇ v)).bddAbove_range
  obtain ⟨B, hB⟩ := this
  have q0 := residueCard_pos₃ v
  refine ⟨|C| * (B * qv v), fun m => ?_⟩
  have h := hB ⟨m + 1, rfl⟩
  have B0 : 0 ≤ B := le_trans (by positivity) h
  simp only [] at h
  rw [div_le_iff₀ (by positivity), pow_succ (qv v)] at h
  push_cast at h
  have h2 : qv v ^ m ≤ qv v ^ (((n : ℝ) ^ 2 - (n - 1) / 2) * m) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (le_mul_of_one_le_left m.cast_nonneg ?_)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [mul_assoc, add_comm]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
  calc _ = B * qv v * qv v ^ m := by ring
    _ ≤ _ := by gcongr
end SymplecticTransfer.HeightsAndSections
