import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogenyGerm

open MvPowerSeries Matrix Filter Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.W
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {io : ℂ →+* ℂ_[p]} {Z : Lin n g} {z w w' : Fin n → ℂ}

abbrev BB (io : ℂ →+* ℂ_[p]) (n : ℕ) : Subring (Fn n) := GermsWithSeriesIn io (S.BoundedPowerSeries ℂ_[p] n).toSubring
def IsSmallOnDisc₃ (io : ℂ →+* ℂ_[p]) (r : ℝ) (F : Fn n) : Prop := AnalyticAt ℂ F 0 ∧ ∀ d ≠ 0, ‖coeff d (T io F)‖ ≤ r
theorem IsSmallOnDisc₃.le {r} {F : Fn n} (a : IsSmallOnDisc₃ io r F) (d) : ‖coeff d (T io F)‖ ≤ max r ‖io (F 0)‖ := by
  by_cases h : d = 0
  · rw [h, T_zero]; exact le_max_right _ _
  · exact le_max_of_le_left (a.2 d h)
theorem IsSmallOnDisc₃.mem {r} {F : Fn n} (a : IsSmallOnDisc₃ io r F) : F ∈ BB io n := ⟨a.1, _, a.le⟩

theorem eventually_isSmallOnDisc_comp_smul {F : Fn n} (h : F ∈ GermsWithSeriesIn io (Cv n p)) {r : ℝ} (r0 : 0 < r) : ∀ᶠ k : ℕ in atTop, IsSmallOnDisc₃ io r (F ∘ (((p : ℂ) ^ k) • ·)) := by
  obtain ⟨c, c1, b⟩ := ((eventually_ge_atTop 1).and (eventually_coeff_bound_of_convergent h.2)).exists
  filter_upwards [small io c, small io (c * c / r)] with k a a'
  refine ⟨h.1.comp_of_eq (analyticAt_const_smul_id _ 0) (smul_zero _), fun d hd => ?_⟩
  rw [scale io _ d F h.1, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (b d) (by positivity)).trans ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  rw [← mul_div_assoc, div_le_one r0, ← mul_assoc] at a'
  exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) a (by rwa [Ne, Finsupp.degree_eq_zero_iff])) (by positivity)).trans a'

theorem pull (f : Φ.Fam l) (hz : z ∈ Φ.T) {τ : (Fin n → ℂ) → Fin n → ℂ} (a : AnalyticAt ℂ τ 0) (t0 : τ 0 = z) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (hu : ∀ i, IsSmallOnDisc₃ io r fun ξ => Φ.y (τ ξ) i - Φ.y z i) {ξ : Fin n → ℂ_[p]} (hξ : ‖ξ‖ < 1) : ∃ x : Fin n → ℂ_[p],
      (∀ i, x i - io (Φ.y z i) = S.ev ξ (T io fun ξ => Φ.y (τ ξ) i - Φ.y z i) ∧ ‖x i - io (Φ.y z i)‖ ≤ r) ∧
      ∀ G ∈ Φ.SlowGrowthSubring io z, G ∘ τ ∈ BB io n ∧ S.ev ξ (T io (G ∘ τ)) = Φ.val io z x G := by
  let β : Fin n → S.BoundedPowerSeries ℂ_[p] n := fun i => ⟨_, (hu i).mem.2⟩
  have b : ∀ i, ‖β i‖ ≤ r := fun i => S.norm_le fun d => ((hu i).le d).trans (by simp [t0, r0])
  have hβ : ‖β‖ < 1 := ((pi_norm_le_iff_of_nonneg r0).2 b).trans_lt r1
  refine ⟨fun i => io (Φ.y z i) + S.ev ξ (β i).1, fun i => ?_, fun G hG => ?_⟩
  · simp only [add_sub_cancel_left]
    exact ⟨rfl, S.ev_le hξ fun d => (S.le_norm _ d).trans (b i)⟩
  obtain ⟨g1, g2⟩ : AnalyticAt ℂ (G ∘ Φ.sec z) 0 ∧ HasPolynomialGrowthCoeff (T io (G ∘ Φ.sec z)) := mem_admissible_iff.1 hG
  have au : AnalyticAt ℂ (fun ξ => Φ.y (τ ξ) - Φ.y z) 0 := ((f.chart.1 z hz).comp_of_eq a t0).sub (analyticAt_const (v := Φ.y z))
  have u0 : (fun ξ => Φ.y (τ ξ) - Φ.y z) 0 = 0 := by simp [t0]
  have e : (G ∘ Φ.sec z) ∘ (fun ξ => Φ.y (τ ξ) - Φ.y z) =ᶠ[nhds 0] G ∘ τ :=
    ((tend a t0).eventually (eventually_section_coordinate_sub f hz)).mono fun ξ k => congrArg G k
  have k := (MvPowerSeries.ext fun d => subst io au u0 β (fun _ => rfl) hβ d _ g1 g2).trans (T_congr io e)
  refine ⟨⟨(g1.comp_of_eq au u0).congr e, k ▸ (S.ev β _).2⟩, ?_⟩
  rw [← k, ev_ev hξ hβ g2, Raw.val_eq]
  simp only [add_sub_cancel_left]
  rfl

end MumfordTateTateForms.LG.LevelRing.W
