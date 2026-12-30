import AnabelianGeometry.TameKummerData.DworkLemma

namespace TameKummerData

open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

def dJ (m N : ℕ) (S : PadicBivariateSeries p) : Prop :=
  ∃ a b r : PadicBivariateSeries p, Integ p a ∧ Integ p b ∧ Integ p r ∧
    S = a * (B4T p 0 ^ (p ^ m) - 1) + b * (B4T p 1 ^ (p ^ m) - 1) + C ((p : ℚ_[p]) ^ N) * r

variable {p}

noncomputable abbrev padicIntInclusion : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

theorem d_integ_iff_map {F : PadicBivariateSeries p} :
    Integ p F ↔ ∃ G : MvPowerSeries (Fin 2) ℤ_[p], map (padicIntInclusion (p := p)) G = F := by
  constructor
  · intro h
    have h' : ∀ k, ‖coeff k F‖ ≤ 1 := h
    refine ⟨fun k => (⟨coeff k F, h' k⟩ : ℤ_[p]), ?_⟩
    ext k
    exact coeff_map _ _ _
  · rintro ⟨G, rfl⟩ k
    rw [coeff_map]
    exact PadicInt.norm_le_one _

theorem d_integ_map (G : MvPowerSeries (Fin 2) ℤ_[p]) : Integ p (map (padicIntInclusion (p := p)) G) :=
  d_integ_iff_map.2 ⟨G, rfl⟩

theorem d_integ_one : Integ p 1 := by
  simpa using d_integ_map (p := p) 1
theorem d_integ_add {F G : PadicBivariateSeries p} (hF : Integ p F) (hG : Integ p G) : Integ p (F + G) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  obtain ⟨B, rfl⟩ := d_integ_iff_map.1 hG
  rw [← map_add]; exact d_integ_map _
theorem d_integ_neg {F : PadicBivariateSeries p} (hF : Integ p F) : Integ p (-F) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  rw [← map_neg]; exact d_integ_map _
theorem d_integ_sub {F G : PadicBivariateSeries p} (hF : Integ p F) (hG : Integ p G) : Integ p (F - G) := by
  rw [sub_eq_add_neg]; exact d_integ_add hF (d_integ_neg hG)
theorem d_integ_mul {F G : PadicBivariateSeries p} (hF : Integ p F) (hG : Integ p G) : Integ p (F * G) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  obtain ⟨B, rfl⟩ := d_integ_iff_map.1 hG
  rw [← map_mul]; exact d_integ_map _
theorem d_integ_pow {F : PadicBivariateSeries p} (hF : Integ p F) (n : ℕ) : Integ p (F ^ n) := by
  obtain ⟨A, rfl⟩ := d_integ_iff_map.1 hF
  rw [← map_pow]; exact d_integ_map _
theorem d_integ_X (i : Fin 2) : Integ p (X i : PadicBivariateSeries p) := by
  have := d_integ_map (p := p) (X i)
  rwa [map_X] at this
end TameKummerData
