import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part03
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Main
import AbelianVarieties.MumfordTate.TateForms.Parts.Part09

open Matrix Fintype
noncomputable section
namespace JetModuleSystems.G
open AbcFoundations HeightLimitLattices FiniteLengthSystem

theorem laws {A : Arith} (dg : Degree A) : ∃ C, 1 ≤ C ∧ (∃ C₁ ≤ C, HtLaws dg C₁) ∧ ∃ C₂ ≤ C, LenLaws dg C₂ := by
  have T := tauLaws dg
  obtain ⟨_, H₀⟩ := htLaws₀ dg formLaws T
  obtain ⟨C₁, H⟩ := htLaws formLaws T H₀
  obtain ⟨C₂, Ln⟩ := lenLaws formLaws T H (morLaws formLaws A) (mapLaws formLaws A)
  exact ⟨max C₁ C₂, H.one_le.trans (le_max_left _ _), ⟨C₁, le_max_left _ _, H⟩, C₂, le_max_right _ _, Ln⟩

theorem low : LowStmt := fun {A} dg => by
  obtain ⟨-, -, ⟨C, -, H⟩, -⟩ := laws dg
  refine ⟨4 * C + 3, fun ι _ S Q k hS hQ hL => ?_⟩
  obtain ⟨u, hu, hb⟩ := MumfordTateTateForms.G.trf Q hQ k hL
  set l := Real.log (2 * card ι + 2) with hl
  have l0 : 0 ≤ l := log_nonneg' _
  have n0 : (0 : ℝ) ≤ card ι := Nat.cast_nonneg _
  have e1 : Real.exp (2 * k) * Real.exp (2 * (3 * l - k)) = (2 * card ι + 2) ^ 6 := by
    rw [← Real.exp_add, show 2 * k + 2 * (3 * l - k) = (6 : ℕ) * l by push_cast; ring, Real.exp_nat_mul, hl, Real.exp_log (by positivity)]
  have h1 := H.le_Ht (intCastMatrix₂ ℚ u) S (Real.exp (2 * (3 * l - k)) • Q) hS (hQ.smul (Real.exp_pos _)) hu fun x => by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (2 * k))
    have e : euc ι (HeightLimitLattices.re (intCastMatrix₂ ℚ u) *ᵥ x) = ∑ i, (∑ j, u i j * x j) ^ 2 := by simp [euclideanForm_apply, HeightLimitLattices.re, intCastMatrix₂, mulVec, dotProduct]
    rw [e, QuadraticMap.smul_apply, smul_eq_mul, ← mul_assoc, e1]
    refine (hb x).trans (mul_le_mul_of_nonneg_right ?_ (hQ.nonneg x))
    calc (card ι : ℝ) ^ 5 ≤ (2 * card ι + 2) ^ 5 := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [H.scale S Q _ hS hQ, ← two_mul] at h1
  have h2 := (tauLaws dg).int u S hS
  have h3 := dg.nonpos _ (Arith.word_map (intCastMatrix₂ ℚ u) hS)
  have h4 := mul_le_mul_of_nonneg_left (mu_two_mul (card ι)) (zero_le_one.trans H.one_le)
  have h5 : l * lg S ≤ mu (card ι) := by rw [mu, mul_comm]; exact mul_le_mul_of_nonneg_right (length_le_fintype_card S) l0
  nlinarith [h2.1, h2.2]

variable {A : Arith} {dg : Degree A} {C : ℝ} {ι : Type} [Fintype ι] {S : A.M.Sub ι} {Q q : Form ι}
end JetModuleSystems.G
