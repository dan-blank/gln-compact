import GaussianModel.AllRanks.TestFunctions.WaveExpansion

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸

variable {ι κ 𝕜 F : Type} [Fintype ι] [Fintype κ] [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N k : ℕ} {M : ℝ}

theorem integral_columns (f : κ → (ι → 𝔸) → 𝕜) : ∫ x : ι × κ → 𝔸, ∏ c, f c (fun i => x (i, c)) = ∏ c, ∫ x, f c x := by
  let e : (κ → ι → 𝔸) ≃ᵐ (ι × κ → 𝔸) := ⟨⟨fun x p => x p.2 p.1, fun x c i => x (i, c), fun _ => rfl, fun _ => rfl⟩,
    show Measurable fun (x : κ → ι → 𝔸) (p : ι × κ) => x p.2 p.1 by fun_prop, measurable_pi_iff.2 fun c => measurable_pi_iff.2 fun i => measurable_pi_apply (i, c)⟩
  have : MeasurePreserving e := ⟨e.measurable, (Measure.pi_eq fun s _ => by
    rw [e.map_apply, show e ⁻¹' Set.univ.pi s = Set.univ.pi fun c => Set.univ.pi fun i => s (i, c) from
      Set.ext fun x => ⟨fun h c _ i => h (i, c), fun h p => h p.2 trivial p.1⟩]
    simp only [volume_pi_pi, Fintype.prod_prod_type_right]).symm⟩
  exact (this.integral_comp' _).symm.trans (integral_fintype_prod_volume_eq_prod f)

theorem coeff_columns (φ : κ → Test ι 𝕜) (j : WaveIndex (ι × κ)) : coeff j (columns φ) = ∏ c, coeff (j.part (·, c)) (φ c) := by
  simp only [coeff_apply, ← integral_columns, wave_eq_columns, columns_apply, Finset.prod_smul]

theorem transform_columns (φ : κ → Test ι ℂ) : transform (columns φ) = columns fun c => transform (φ c) := by
  ext; simp only [transform_apply, columns_apply, ← integral_columns, smul_eq_mul, Finset.prod_mul_distrib, ← WaveIndex.psi_sum, Finset.sum_neg_distrib,
    dotProduct, Fintype.sum_prod_type_right]

variable (𝕜) in
def ofReal : Test ι ℝ →ₗ[ℝ] Test ι 𝕜 := map RCLike.ofRealCLM

@[simp] theorem ofReal_apply (φ : Test ι ℝ) (x) : ofReal 𝕜 φ x = φ x := rfl
@[simp] theorem ofReal_real (φ : Test ι ℝ) : ofReal ℝ φ = φ := rfl
@[simp] theorem ofReal_complex (φ : Test ι ℝ) : ofReal ℂ φ = toComplex φ := rfl

theorem sums_scalar (φ : Test ι 𝕜) : Sums (fun j => coeff j φ • ofReal 𝕜 (modulatedWindow j)) φ.level φ := by
  convert φ.sums_wave_smulRight_coeff using 2; ext; simp [RCLike.real_smul_eq_coe_mul, mul_comm]

theorem BoundedAt.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Test ι E → F} {D : ℕ} (b : BoundedAt T N) (d : D ∣ N) : BoundedAt T D :=
  b.imp fun _ ⟨C, h⟩ => ⟨C, fun φ l => h φ (l.trans d)⟩

def synth (v : WaveIndex ι → F) (φ : Test ι 𝕜) : F := ∑' j, coeff j φ • v j

def extend (T : (κ → Test ι ℝ) → F) (Ψ : Test (ι × κ) 𝕜) : F := synth (fun j => T fun c => modulatedWindow (j.part (·, c))) Ψ

theorem WaveIndex.size_part_le (j : WaveIndex ι) {f : κ → ι} (h : f.Injective) : (j.part f).size ≤ j.size := by
  have (t : ι → ℚ) : ‖real (rat (t ∘ f))‖ ≤ ‖real (rat t)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt ((Finset.sum_map .univ ⟨f, h⟩ (‖real (rat t) ·‖ ^ 2)).ge.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))
  unfold size; gcongr <;> apply this

end Grand.Test
