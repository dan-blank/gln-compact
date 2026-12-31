import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.TensorPowers

open Finset Matrix
noncomputable section
namespace HeightLimitLattices.Dat
open MumfordTateTateForms
variable {K : IntermediateField ℚ ℂ} {n k : ℕ} (X : GalRep K n)

theorem chi_eq {M : ℕ} (hM : M ≠ 0) (γ) (a : ℕ) (h : γ (ee (1 / M)) = ee (1 / M) ^ a) : X.χ M γ = a := by
  haveI : NeZero M := ⟨hM⟩
  rw [X.χ_spec M hM, expTwoPiI_one_div_pow, expTwoPiI_one_div_pow, ZMod.natCast_zmod_val] at h
  exact ZMod.injective_stdAddChar h

theorem castHom_chi {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ) : ZMod.castHom h (ZMod M) (X.χ N γ) = X.χ M γ := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨d, rfl⟩ := h
  have hM : M ≠ 0 := left_ne_zero_of_mul hN
  have hd : d ≠ 0 := right_ne_zero_of_mul hN
  have e : ee (1 / M) = ee (1 / (M * d : ℕ)) ^ d := by
    rw [ee, ee, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [chi_eq X hM γ (X.χ (M * d) γ).val (by rw [e, map_pow, X.χ_spec _ hN, ← pow_mul, ← pow_mul, mul_comm d])]
  simp

def T (k M : ℕ) (γ : ℂ ≃ₐ[K] ℂ) (v : (Fin (2 * k) → Fin n) → ZMod M) : (Fin (2 * k) → Fin n) → ZMod M :=
  X.χ M γ ^ k • (tens (2 * k) (X.r M γ⁻¹)ᵀ *ᵥ v)
def gU (N : ℕ) (γ : ℂ ≃ₐ[K] ℂ) : (Matrix (Fin n) (Fin n) (ZMod N))ˣ where
  val := X.χ N γ⁻¹ • (X.r N γ)ᵀ
  inv := X.χ N γ • (X.r N γ⁻¹)ᵀ
  val_inv := by simp [smul_smul, ← transpose_mul, ← map_mul]
  inv_val := by simp [smul_smul, ← transpose_mul, ← map_mul]

theorem chr_eq {N : ℕ} [NeZero N] (γ) (a : Fin n → ℤ) (x : Fin n → ZMod N) :
    chr (γ (ee (1 / N))) ((gU X N γ).1 *ᵥ fun l => (a l : ZMod N)) x =
      ee (∑ i, (a i : ℝ) * pt N (X.r N γ *ᵥ x) i) := by
  have hc : X.χ N γ * X.χ N γ⁻¹ = 1 := by rw [← map_mul]; simp
  rw [exp_sum_eq_stdAddChar_dotProduct, chr, X.χ_spec N (NeZero.ne N), ← pow_mul, expTwoPiI_one_div_pow]
  congr 1
  simp only [gU, Nat.cast_mul, ZMod.natCast_zmod_val, smul_mulVec, smul_dotProduct, smul_eq_mul, ← mul_assoc, hc,
    one_mul, mulVec_transpose, dotProduct_mulVec]

theorem sub_iff {N d : ℕ} (hN : N ≠ 0) (a y y' : ℤ) :
    ((a - N * y : ℤ) : ZMod (N * d)) = ((a - N * y' : ℤ) : ZMod (N * d)) ↔ (d : ℤ) ∣ y - y' := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, show a - N * y' - (a - N * y) = N * (y - y') by ring, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hN)]

end HeightLimitLattices.Dat
