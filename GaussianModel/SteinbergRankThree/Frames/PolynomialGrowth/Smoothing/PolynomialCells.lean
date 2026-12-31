import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Function

variable {G : HaarGroup} {t ε : ℝ} {p : Profile G → Prop} {𝒦 : Set G}

namespace Smooth

theorem exists_plateau (q : 0 < t) (h : ∀ᶠ ψ in plateau G t, p ψ) : ∃ V ∈ 𝓝 (1 : G), ∀ φ : Profile G, φ ≠ 0 → tsupport φ ⊆ V → φ.peak ≤ 1 →
    ∃ ψ : Profile G, p ψ ∧ support ψ ⊆ support φ ∧ t ^ 2 / 2 * φ.area ≤ ψ.area := by
  obtain ⟨⟨V, δ⟩, ⟨n, d⟩, h⟩ := ((((𝓝 (1 : G)).basis_sets.smallSets.comap _).inf_principal _).inf
    ((nhds_basis_Ioo_pos (1 : ℝ)).comap _)).eventually_iff.1 h
  obtain ⟨r, a, b⟩ := exists_between (max_lt (sub_lt_self (1 : ℝ) d) one_half_lt_one)
  rw [max_lt_iff] at a
  refine ⟨V, n, fun φ z s k => ?_⟩
  have o := φ.continuous.isOpen_support
  have f := measure_ne_top_of_subset (subset_tsupport φ) (φ.hasCompactSupport.measure_ne_top (μ := volume))
  have A : φ.area ≤ volume.real (support φ) := by
    rw [← integral_indicator_one o.measurableSet]
    refine integral_mono φ.integrable_sq ((integrableOn_const f).integrable_indicator o.measurableSet) fun g => Set.le_indicator_apply
      (fun _ => pow_le_one₀ (φ.nonneg g) ((φ.le_peak g).trans k)) fun h => by simp [notMem_support.1 h]
  have O := (Divisor.area_pos.2 z).trans_le A
  have r0 : 0 < r := one_half_pos.trans a.2
  obtain ⟨K, sK, c, l⟩ := o.exists_lt_isCompact ((ENNReal.ofReal_lt_iff_lt_toReal (mul_pos r0 O).le f).2 (mul_lt_of_lt_one_left O b))
  have l : _ < volume.real K := (ENNReal.ofReal_lt_iff_lt_toReal (mul_pos r0 O).le c.measure_ne_top).1 l
  obtain ⟨ψ, sψ, top, le⟩ : ∃ ψ : Profile G, tsupport ψ ⊆ support φ ∧ K ⊆ {g | ψ g = t} ∧ ∀ g, ψ g ≤ t := by
    obtain ⟨χ, -, sχ, one, le⟩ := (⊥ : Level G).exists_cutoff c (by rintro g m _ ⟨⟩; simpa) (o.mem_nhdsSet.2 sK)
    exact ⟨t • χ, (Divisor.tsupport_smul_subset ..).trans sχ, fun g m => by simp [one g m, q.le], fun g => by simpa [q.le, q] using le g⟩
  have i : {g | ψ g = t} ⊆ tsupport ψ := fun g h => subset_tsupport _ (h.trans_ne q.ne')
  have f' := measure_ne_top_of_subset sψ f
  have v₁ := measureReal_mono top (measure_ne_top_of_subset i f'); have v₂ := measureReal_mono i f'; have v₃ := measureReal_mono sψ f
  have w : 0 < volume.real (tsupport ψ) := by linarith [mul_pos r0 O]
  have B : t ^ 2 / 2 * φ.area ≤ ψ.area := by
    grw [← ψ.le_area q.le fun g m => (top m).ge, ← l, ← a.2, A]; exact le_of_eq (by ring)
  exact ⟨ψ, h ⟨⟨sψ.trans ((subset_tsupport φ).trans s), Divisor.area_pos.1 (B.trans_lt' (mul_pos (by positivity) (Divisor.area_pos.2 z))), le⟩,
    a.1.trans ((lt_div_iff₀ w).2 (by nlinarith)), (div_le_one_of_le₀ v₂ w.le).trans_lt (lt_add_of_pos_right _ d)⟩, (subset_tsupport ψ).trans sψ, B⟩

theorem tendsto_conj_plateau (c : IsCompact 𝒦) :
    Tendsto (fun x : Profile G × G => (x.2 • x.1).about x.2⁻¹) (plateau G t ×ˢ 𝓟 𝒦) (plateau G t) := by
  refine tendsto_plateau (fun V n => ?_) ((plateau_bounds.prod_inl _).mono fun x h g => by simpa using h.2 _)
    ((tendsto_share_plateau.comp tendsto_fst).congr fun x => ?_)
  · have w := c.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun u g => g * u * g⁻¹ ∈ V) fun g _ =>
      Continuous.tendsto' (f := fun x : G × G => x.2 * x.1 * x.2⁻¹) (by fun_prop) (1, g) 1 (by simp) n
    refine eventually_prod_principal_iff.2 ((plateau_support w).mono fun α s g m u h => ?_)
    rw [Divisor.tsupport_about_eq, Divisor.tsupport_translate_eq] at h
    simpa using s h g m
  · rw [Divisor.tsupport_about_eq, Divisor.tsupport_translate_eq,
      show {g | (x.2 • x.1).about x.2⁻¹ g = t} = (· * x.2) ⁻¹' ((x.2⁻¹ * ·) ⁻¹' {g | x.1 g = t}) by simp]
    simp only [Measure.real, measure_preimage_mul_right, measure_preimage_mul, comp_apply]

end Smooth

end SteinbergRankThree
