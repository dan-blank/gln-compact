import GaussianModel.MaassForms.Adelic.Measure.SiegelReduction

noncomputable section
namespace Maass.Adelic
open Filter Topology Set
open scoped MatrixGroups Pointwise
attribute [-simp] Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Set (G ℓ)}

namespace AdelicHaarMeasure
variable {γ δ : RationalGLUnitDet ℓ} {r s : ℕ}

def Within (r : ℕ) (γ : RationalGLUnitDet ℓ) : Prop := ∀ i j, ‖(γ.1 i j : ℚ_[ℓ])‖ ≤ ℓ ^ r

theorem Within.inv (h : Within r γ) : Within r γ⁻¹ := by
  have := mem_rationalGLUnitDet.1 γ.2
  simp_all [Within, Matrix.inv_def, Matrix.adjugate_fin_two]

theorem Within.mul (a : Within r γ) (b : Within s δ) : Within (r + s) (γ * δ) := fun i j => by
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [Rat.cast_mul, norm_mul, pow_add]; gcongr; exacts [a i k, b k j]

theorem exists_le_card : ∃ K : Set (G ℓ), IsCompact K ∧ ∀ g : G ℓ, ∃ s : Finset (Γv ℓ 0), alt g ≤ s.card ∧ ∀ γ ∈ s, g * γ * g⁻¹ ∈ K := by
  obtain ⟨K, c, h⟩ := exists_reduced (ℓ := ℓ)
  refine ⟨K * (real '' (upper '' Icc 0 1) * (U ℓ 1 : Set (G ℓ))) * K⁻¹,
    (c.mul (((isCompact_Icc.image continuous_upper).image continuous_real).mul isCompact_level)).mul c.inv, fun g => ?_⟩
  obtain ⟨k, m, δ, d, e⟩ := h g
  have p := alt_gt g
  generalize alt g = Y at e p
  refine ⟨(Finset.range ⌈Y⌉₊).map ⟨fun n : ℕ => ⟨_, mul_mem (mul_mem (inv_mem d) (int_mem_Γv (upper n))) d⟩, fun a b h => ?_⟩,
    by simpa using Nat.le_ceil Y, Finset.forall_mem_map.2 fun n l => ?_⟩
  · rw [Subtype.mk.injEq, mul_left_inj, mul_right_inj, ← mul_inv_eq_one, ← map_inv, ← map_inv, ← map_mul, ← map_mul, rat_eq_one] at h
    obtain ⟨q, h⟩ := h
    rw [coe_intSLToRationalGL] at h
    simpa [neg_add_eq_zero, eq_comm (a := b)] using congr($h 0 1)
  have l := (Nat.lt_ceil.1 (Finset.mem_range.1 l)).le
  refine ⟨_, mul_mem_mul m (mul_mem_mul ⟨_, ⟨n / Y, ⟨by positivity, (div_le_one p).2 l⟩, rfl⟩, rfl⟩ (int_mem_U (upper n))), _, inv_mem_inv.2 m, ?_⟩
  have : upper (n / Y) = dilation Y * (upper (n : ℤ)).map (Int.castRingHom ℝ) * (dilation Y)⁻¹ := by
    obtain ⟨t, z, y, e⟩ := exists_dilation p
    rw [eq_mul_inv_iff_mul_eq, map_upper]
    ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, e]
    fin_cases i <;> fin_cases j <;> simp [y]; field
  change _ * k⁻¹ = g * (δ⁻¹ * rat (intSLToRationalGL (upper n)) * δ) * g⁻¹
  rw [this, map_mul, mul_assoc (real _), (commute_real_fin _ _).eq, rat_int, e, map_mul, map_inv]; group

end AdelicHaarMeasure
open AdelicHaarMeasure

end Maass.Adelic
