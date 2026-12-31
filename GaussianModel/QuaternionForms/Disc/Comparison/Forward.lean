import GaussianModel.QuaternionForms.Disc.Comparison.Parameter
import GaussianModel.QuaternionForms.Disc.Comparison.ChartRules
import GaussianModel.QuaternionForms.Disc.Comparison.GreenMeasure
import GaussianModel.QuaternionForms.Disc.Comparison.BorelProfiles

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite MeasureTheory
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal

variable {F D : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {U : Space F} {T : SeriesSpace F}

namespace Space.Basis

variable (B : U.Basis T) {f : (𝒪 F)⟦X⟧} (J : Jets U)

def vec : (𝒪 F)⟦X⟧ ≃+ (ℕ → 𝒪 F) where
  toFun f := Row.map (𝒪.ofConst F).toRingHom B.α (ser.symm f)
  invFun φ := ser (Row.map (𝒪.ofConst F).toRingHom B.α⁻¹.1 φ)
  left_inv _ := by simp [-Row.mul_apply, ← Row.mul_apply, ← map_mul]
  right_inv _ := by simp [-Row.mul_apply, ← Row.mul_apply, ← map_mul]
  map_add' := by simp

theorem vec_apply : B.vec f = Row.map (𝒪.ofConst F).toRingHom B.α (ser.symm f) := rfl
theorem on_vec {a g} (h : U.row a * B.α.1 = B.α.1 * toeplitzHom g) : U.on a (B.vec f) = B.vec ((𝒪.ofConst F).series g * f) := by
  rw [on_eq, vec_apply, ← Row.mul_apply, ← map_mul, h, map_mul, Row.mul_apply, vec_apply]
  exact congrArg _ (ser.injective (by simp [NHom.series_apply₁]))

def chart : Chart T U (.id F) where
  m := 1
  S := ⟨1, fun _ => B.α, fun _ => B.α⁻¹.1, by simp, by simp⟩
  apart := one_apart
  lies := (B.lies.mono (T.frames_zero_fst ▸ range_comp_subset_range (2 * ·) (T.frames 0))).of fun g e => Split.ext (smul_one g) (funext fun _ => e)
    (funext fun _ => by simp only [Split.smul_β, ← Ring.inverse_unit, smul_inverse, e])
  sites := B.sites.mono (T.frames_zero_fst ▸ range_comp_subset_range (2 * ·) (T.frames 0))
  const := U.on_const
  act h _ φ := by
    have := congrArg B.vec.symm (B.on_vec (f := B.vec.symm φ) (B.act (apart_of_frames h)))
    rwa [B.vec.apply_symm_apply, B.vec.symm_apply_apply] at this

def ker : RIdeal (𝒪 F)⟦X⟧ := .mk' {f | J.j (B.vec f) = 0} (by simp) (by simp +contextual) fun f h g => J.eq_zero fun N => by
  have x n : J.j (B.vec (X ^ n * f)) = 0 := by
    induction n with
    | zero => simpa
    | succ n i => simpa [B.on_vec B.var, pow_succ', mul_assoc] using J.ker_act B.apart _ i
  obtain ⟨n, t⟩ := ((Row.map (𝒪.ofConst F).toRingHom B.α * toeplitzHom f).eventually N).exists
  have e φ : (Row.map (𝒪.ofConst F).toRingHom B.α * toeplitzHom f) φ = B.vec (f * ser φ) := rfl
  refine ⟨_, t _ (sub_mem_tail (ser.symm g) n), ?_⟩
  simp only [map_sub, map_sum, map_smul]
  simp [-Row.mul_apply, e, (PowerSeries.commute_X_pow f _).eq, x]

theorem mem_ker : f ∈ B.ker J ↔ B.vec f ∈ J.ker := .rfl

end Space.Basis

variable [VComplete F] {S : Scaling F D}

end QuaternionForms.DiscComparison
