import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierOperator.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem valuation_pow_mul_unif_pow_ne (p : ℕ) [hp : Fact p.Prime] {V : C.CurvePlace₂} {τ : C.F} (hτ : B.IsUnif V τ)
    (hdisc : ∀ f : C.F, f ≠ 0 → ∃ m : ℤ, V.1.valuation f = V.1.valuation τ ^ m) (b : Fin p → C.F) :
    ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)), i ≠ j →
      b i ^ p * τ ^ (i : ℕ) ≠ 0 → b j ^ p * τ ^ (j : ℕ) ≠ 0 →
      V.1.valuation (b i ^ p * τ ^ (i : ℕ)) ≠ V.1.valuation (b j ^ p * τ ^ (j : ℕ)) := by
  have g0 := valuation_unif_pos hτ
  have hinj := (zpow_right_strictAnti₀ g0 hτ.1).injective
  intro i _ j _ hij hi hj
  have hbi : b i ≠ 0 := fun h => hi (by rw [h, zero_pow hp.out.ne_zero, zero_mul])
  have hbj : b j ≠ 0 := fun h => hj (by rw [h, zero_pow hp.out.ne_zero, zero_mul])
  obtain ⟨mi, hmi⟩ := hdisc _ hbi
  obtain ⟨mj, hmj⟩ := hdisc _ hbj
  rw [valuation_pow_mul_unif_pow p hτ _ mi hmi, valuation_pow_mul_unif_pow p hτ _ mj hmj]
  intro heq
  have h2 := hinj heq
  have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
  have hj' : ((j : ℕ) : ℤ) < p := by exact_mod_cast j.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
  have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ p := by positivity
  rcases lt_trichotomy mi mj with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_right (show mi + 1 ≤ mj by omega) hp0]
  · subst h
    exact hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ))))
  · nlinarith [mul_le_mul_of_nonneg_right (show mj + 1 ≤ mi by omega) hp0]

end PadicSections.G.Mv
