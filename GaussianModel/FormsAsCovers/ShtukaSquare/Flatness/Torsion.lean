import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Modules
import GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

variable {R : Type} [Sections R] {s c ρ m : R} {t w t₀ ε C : ℝ}

theorem exists_complete (s : R) : ∃ c ∈ consts R, ‖c‖ ≤ 1 - ‖s‖ ∧ IsUnit (s + c) := by
  let _ : Grand.Variety.Consts (QuaternionForms.Const R) R := ⟨Const.incl R⟩
  have : Grand.Variety.Serves (QuaternionForms.Const R) R := ⟨fun g T x c f =>
    let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f; ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩⟩
  obtain ⟨c, h⟩ := Grand.Variety.exists_isUnit_add (QuaternionForms.Const R) s
  exact ⟨c, c.mem, h⟩

namespace Space
variable (Y : Space R) {X : Submodule Y.Λ Y.Amb}

theorem len_const (h : c ∈ consts R) (t) : Y.len (Y.im c t) = ‖c‖ * Y.len (Y.Γ t) := by
  have := Y.toMod.len_const h t
  rwa [Mod.im, sub_zero] at this

theorem le_len_im (h : s ∈ sec R w) (t) : ‖s‖ * Y.len (Y.Γ t) ≤ Y.len (Y.im s t) := by
  obtain ⟨c, m, l, u⟩ := exists_complete s
  have : Y.len (Y.im (s + c) t) ≤ Y.len (Y.im s t) + Y.len (Y.im c t) := ENNReal.toReal_le_add ((Y.G.mono_left (Y.times_le.2 fun ξ k =>
    add_smul s c ξ ▸ Submodule.add_mem_sup ⟨ξ, k, rfl⟩ ⟨ξ, k, rfl⟩)).trans (Y.G.sup_le_add ..)) (Y.ne_top (Y.im_le h t)) (Y.ne_top (Y.im_le (const_mem m) t))
  rw [Y.len_const m, Y.len_times u] at this
  nlinarith [Y.len_nonneg (Y.Γ t)]

theorem len_le_rank (h : X ≤ Y.Γ t) (k : X ≤ Y.times ρ ⊤) : Y.len X ≤ ‖ρ‖ * Y.len (Y.Γ t) := by
  obtain ⟨q, reg⟩ := OpField.regular ρ
  obtain ⟨c, m, l, u⟩ := exists_complete (1 - ρ * q)
  rw [rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg, sub_sub_cancel] at l
  rw [← Y.len_times u]
  refine (Y.len_mono (X' := Y.im c t) (Y.times_le.2 fun ξ x => ⟨ξ, h x, ?_⟩) (Y.im_le (const_mem m) t)).trans ((Y.len_const m t).trans_le (by gcongr; exact Y.len_nonneg _))
  obtain ⟨η, -, rfl⟩ := k x
  simp [← mul_smul, add_mul, sub_mul, reg]

theorem im_le_of_dvd (h : ρ ∣ s) : Y.im s t ≤ Y.times ρ ⊤ := let ⟨_, e⟩ := h; e ▸ (Y.times_mul ..).trans_le (Y.times_mono le_top)

structure Ample : Prop where
  volume : ∃ v > 0, ∃ d : ℕ, ∀ t > 0, Y.len (Y.Γ t) = v * t ^ d
  unit {t : ℝ} : 0 ≤ t → ∃ s ∈ sec R t, IsUnit s

end Space

variable {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R}

end FormsAsCovers.Blur
