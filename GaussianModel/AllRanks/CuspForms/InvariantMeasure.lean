import GaussianModel.AllRanks.CuspForms.DeterminantCentre

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : GA n E → V} {f : GA n E → ℂ}

instance sFinite_vol : SFinite (vol n E) := inferInstanceAs (SFinite (Measure.restrict ..))

theorem map_involution {e : GA n E → GA n E} (m : Measurable e) (i : e.Involutive) (_ : (Measure.haar.map e).IsMulLeftInvariant)
    (_ : IsFiniteMeasureOnCompacts (Measure.haar.map e)) : Measure.haar.map e = .haar := by
  obtain ⟨c, h⟩ : ∃ c : ℝ≥0, Measure.haar.map e = c • .haar := ⟨_, Measure.isMulLeftInvariant_eq_smul ..⟩
  obtain ⟨K, k, near⟩ := exists_compact_mem_nhds (1 : GA n E)
  have := congr(($h).map e K)
  rw [Measure.map_map m m, i.comp_self, Measure.map_id, Measure.map_smul _ m.aemeasurable, h, smul_smul, Measure.coe_nnreal_smul_apply, eq_comm,
    ENNReal.mul_eq_right (Measure.measure_pos_of_mem_nhds _ near).ne' k.measure_ne_top, ENNReal.coe_eq_one, ← sq, pow_eq_one_iff] at this
  simp [h, this.resolve_right two_ne_zero]

instance isInvInvariant_haar : (Measure.haar : Measure (GA n E)).IsInvInvariant :=
  ⟨map_involution continuous_inv.measurable inv_inv (inferInstanceAs Measure.haar.inv.IsMulLeftInvariant)
    (inferInstanceAs (IsFiniteMeasureOnCompacts Measure.haar.inv))⟩

def dualEquiv : GA n E ≃ₜ* GA n E := ⟨⟨⟨dual, dual, dual_dual, dual_dual⟩, map_mul _⟩, continuous_dual, continuous_dual⟩

theorem embedding_dual : MeasurableEmbedding (dual : GA n E → _) := dualEquiv.toHomeomorph.measurableEmbedding

theorem preserving_dual : MeasurePreserving dual (.haar : Measure (GA n E)) .haar :=
  have := (dualEquiv (n := n) (E := E)).isHaarMeasure_map .haar
  ⟨embedding_dual.measurable, map_involution embedding_dual.measurable dual_dual this.2 this.1⟩

theorem integral_dual (u : GA n E → V) : ∫ g, u (dual g) ∂.haar = ∫ g, u g ∂.haar := preserving_dual.integral_comp embedding_dual u

theorem fundamental_dual : IsFundamentalDomain (Series.rationals n E) (dual ⁻¹' region n E) .haar := by
  refine .mk' (embedding_dual.measurable measurableSet_region).nullMeasurableSet fun g => ?_
  obtain ⟨γ, m, u⟩ := existsUnique_region (dual g)
  simp only [Set.mem_preimage, Subgroup.smul_def, smul_eq_mul, map_mul]
  refine ⟨⟨_, dual γ, rfl⟩, m, ?_⟩
  rintro ⟨_, δ, rfl⟩ m
  obtain rfl := u (dual δ) m
  rfl

theorem lintegral_vol_dual {u : GA n E → ℝ≥0∞} (left : ∀ γ g, u (global γ * g) = u g) : ∫⁻ g, u (dual g) ∂vol n E = ∫⁻ g, u g ∂vol n E :=
  (isFundamentalDomain_region.setLIntegral_eq fundamental_dual _ (by rintro ⟨_, γ, rfl⟩ g; exact (congrArg u (map_mul ..)).trans (left (dual γ) _))).trans
    (preserving_dual.setLIntegral_comp_preimage_emb embedding_dual u _)

theorem integral_vol_dual (left : ∀ γ g, u (global γ * g) = u g) : ∫ g, u (dual g) ∂vol n E = ∫ g, u g ∂vol n E :=
  (isFundamentalDomain_region.setIntegral_eq fundamental_dual (by rintro ⟨_, γ, rfl⟩ g; exact (congrArg u (map_mul ..)).trans (left (dual γ) _))).trans
    (preserving_dual.setIntegral_preimage_emb embedding_dual u _)

variable [NeZero n]

theorem exists_scale (t : ℝ) : ∃ s, ∀ g : GA n E, detPos (g * scale s) = detPos g + t :=
  ⟨-t / (n * Module.finrank ℚ E), fun g => by have := NeZero.ne n; have := degree_ne_zero E; simp; field_simp⟩

variable (n E) in
theorem map_detPos : ∃ c : NNReal, c ≠ 0 ∧ (vol n E).map detPos = c • volume := by
  have m := (continuous_detPos (n := n) (E := E)).measurable
  have : ((vol n E).map detPos).IsAddLeftInvariant := ⟨fun t => Measure.ext_of_lintegral _ fun f c => by
    obtain ⟨s, e⟩ := exists_scale (n := n) (E := E) t
    rw [lintegral_map c (measurable_const_add t), lintegral_map (by fun_prop) m, lintegral_map c m]
    simpa only [e, add_comm] using lintegral_vol_mul (f := fun g : GA n E => f (detPos g)) (by simp) (scale s)⟩
  have : IsFiniteMeasureOnCompacts ((vol n E).map detPos) := ⟨fun K k => by
    obtain ⟨T, b⟩ := k.isBounded.exists_norm_le
    rw [Measure.map_apply m k.measurableSet]
    exact (measure_mono fun g => b (detPos g)).trans_lt (vol_slab_lt_top T)⟩
  obtain ⟨c, e⟩ : ∃ c : ℝ≥0, (vol n E).map detPos = c • volume := ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩
  refine ⟨c, fun z => ?_, e⟩
  rw [z, zero_smul, Measure.map_eq_zero_iff m.aemeasurable, vol, Measure.restrict_eq_zero] at e
  exact isFundamentalDomain_region.measure_ne_zero (NeZero.ne _) e

theorem integrable_detPos {χ : ℝ → V} (i : Integrable χ) : Integrable (fun g => χ (detPos g)) (vol n E) := by
  obtain ⟨c, -, e⟩ := map_detPos n E
  exact Integrable.comp_measurable (e ▸ i.smul_measure_nnreal) continuous_detPos.measurable

end Grand.Cusp
