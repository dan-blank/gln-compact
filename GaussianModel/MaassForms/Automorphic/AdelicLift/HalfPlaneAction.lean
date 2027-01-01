import GaussianModel.MaassForms.Adelic.HaarMeasure
import GaussianModel.MaassForms.Adelic.HilbertSchmidt

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup Matrix
open scoped MatrixGroups NNReal Pointwise

theorem eq_smul_volume (ν : Measure ℍ) [IsFiniteMeasureOnCompacts ν] (h : ∀ r : SL(2, ℝ), ν.map (r • ·) = ν) : ∃ c : ℝ≥0, ν = c • volume := by
  let _ : Mul ℍ := ⟨fun z w => ⟨z.re + z.im * w, by simpa using mul_pos z.im_pos w.im_pos⟩⟩
  let _ : One ℍ := ⟨I⟩
  let _ : Inv ℍ := ⟨fun z => ⟨(.I - z.re) / z.im, by simpa using z.im_pos⟩⟩
  have m (z w : ℍ) : ((z * w : ℍ) : ℂ) = (z : ℂ).re + (z : ℂ).im * w := rfl
  have o : ((1 : ℍ) : ℂ) = .I := rfl
  have i (z : ℍ) : ((z⁻¹ : ℍ) : ℂ) = (.I - z.re) / z.im := rfl
  let _ : Group ℍ := .ofLeftAxioms (fun a b c => by ext; simp only [m]; simp; ring) (fun a => by ext; simp only [m, o]; simp)
    fun a => by ext; simp only [m, o, i]; apply Complex.ext <;> simp [a.im_ne_zero]; ring
  have : ContinuousMul ℍ := ⟨.upperHalfPlaneMk (by fun_prop) _⟩
  have : ContinuousInv ℍ := ⟨.upperHalfPlaneMk (.div₀ (by fun_prop) (by fun_prop) fun z => by simp [z.im_ne_zero]) _⟩
  have : IsTopologicalGroup ℍ := {}
  have l (ν : Measure ℍ) (h : ∀ r : SL(2, ℝ), ν.map (r • ·) = ν) : ν.IsMulLeftInvariant := ⟨fun z => by
    convert h z.toSL2R using 3 with w
    have s : (z.im : ℂ) = √z.im * √z.im := mod_cast (Real.mul_self_sqrt z.im_pos.le).symm
    have n : (√z.im : ℂ) ≠ 0 := mod_cast (by positivity : √z.im ≠ 0)
    ext; simp [m, coe_specialLinearGroup_apply, s]; field_simp; ring⟩
  have := l ν h
  have := l volume fun r => (measurePreserving_smul (SpecialLinearGroup.mapGL ℝ r) volume).map_eq
  have : NeZero (volume : Measure ℍ) := ⟨fun z => by
    rw [volume_def, withDensity_eq_zero_iff (Measurable.aemeasurable (by fun_prop))] at z
    have k : (volume.comap UpperHalfPlane.coe) univ = 0 := by simpa [EventuallyEq, ae_iff, ← NNReal.coe_eq_zero, im_ne_zero] using z
    rw [measurableEmbedding_coe.comap_apply, image_univ] at k
    exact isOpenEmbedding_coe.isOpen_range.measure_ne_zero _ (range_nonempty _) k⟩
  have : (volume : Measure ℍ).IsHaarMeasure := {}
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul ν volume⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ}

def atReal : GL (Fin 2) (𝔸 ℓ) →* GL (Fin 2) ℝ := GeneralLinearGroup.map (RingHom.fst _ _)

scoped instance : MulAction (G ℓ) ℍ := .compHom ℍ (M := Equiv.Perm ℍ) (N := G ℓ) <|
  QuotientGroup.lift _ ((MulAction.toPermHom _ ℍ).comp (atReal.comp (AdelicGLRationalDet ℓ).subtype)) fun g (m : g.1 ∈ Subgroup.center _) => by
    obtain ⟨u, e⟩ := GeneralLinearGroup.center_eq_range_scalar.le m
    ext1 z
    simp [← e, atReal, GeneralLinearGroup.map_scalar]

@[simp] theorem real_smul (r) (z : ℍ) : real (ℓ := ℓ) r • z = r • z := congrArg (· • z) (Units.ext rfl : atReal _ = SpecialLinearGroup.mapGL ℝ r)

@[simp] theorem fin_smul (u) (z : ℍ) : fin (ℓ := ℓ) u • z = z := (congrArg (· • z) (Units.ext rfl : atReal (slToAdelicGL (pairSL (1, u))).1 = 1)).trans (one_smul _ _)

@[simp] theorem int_smul (γ : SL(2, ℤ)) (z : ℍ) : rat (intSLToRationalGL (ℓ := ℓ) γ) • z = γ • z := by rw [rat_int, mul_smul, fin_smul, real_smul]; rfl

scoped instance : ContinuousSMul (G ℓ) ℍ := ⟨(isOpenQuotientMap_cls.prodMap .id).continuous_comp_iff.1 <|
  have : Continuous (atReal (ℓ := ℓ)) := Units.continuous_map (continuous_id.matrix_map continuous_fst)
  show Continuous fun p : AdelicGLRationalDet ℓ × ℍ => atReal p.1.1 • p.2 by fun_prop⟩

variable (ℓ M) in
def part : Subgroup (G ℓ) where
  carrier := {g | ∃ r, ∃ u ∈ level ℓ 1 M, real r * u = g}
  one_mem' := ⟨1, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨r, u, a, rfl⟩ ⟨s, v, b, rfl⟩
    exact ⟨r * s, u * v, mul_mem a b, by rw [map_mul, (commute_real_level a s).mul_mul_mul_comm]⟩
  inv_mem' := by rintro _ ⟨r, u, a, rfl⟩; exact ⟨r⁻¹, u⁻¹, inv_mem a, by rw [map_inv, (commute_real_level a r).mul_inv]⟩

omit [Fact ℓ.Prime] in
theorem ne_zero (n : ¬ℓ ∣ M) : M ≠ 0 := by rintro rfl; simp at n

theorem mem_Gamma0 {γ : SL(2, ℤ)} : γ ∈ Gamma0 M ↔ (M : ℤ) ∣ γ 1 0 := by rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

end Maass.Automorphic.Lift
