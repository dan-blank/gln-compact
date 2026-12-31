import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Height

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory
variable {n a k : ℕ} {c : Chain n} {R : ℝ}

theorem level_widen_dvd (R) (φ : Test (Fin n) ℝ) : (widen R φ).level ∣ φ.level := by
  unfold widen; split_ifs
  · rfl
  · simpa using Test.level_dilate_dvd (a := idele _ 1) one_ne_zero (by simp [one_mem]) (by simp [one_mem]) φ

theorem seminorm_widen_le (p : 0 < R) (φ : Test (Fin n) ℝ) (k) : (widen R φ).seminorm k ≤ (max 1 R * max 1 R⁻¹) ^ k * φ.seminorm k := by
  simpa [widen, p.ne', abs_of_pos p] using Test.seminorm_dilate_le (idele (.mk0 R p.ne') 1) φ k

end FormsAsCovers.Blur.Hodge
