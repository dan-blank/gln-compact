import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Cylinder
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Filter Topology Set Real MeasureTheory
open Complex (I)
open scoped ComplexConjugate

variable {d : ℝ} {N : ℕ} {G H A B : ℂ → ℂ × ℂ → ℂ} (ℓ : ℂ × ℂ →L[ℝ] ℝ)

def bell (d : ℝ) (x : ℂ) : ℝ := (1 + ‖x‖) ^ (-(2 + d))

theorem bell_pos (x) : 0 < bell d x := by unfold bell; positivity

theorem integrable_bell (p : 0 < d) : Integrable (bell d) := integrable_one_add_norm (by simpa [Complex.finrank_real_complex])

variable (d G) in
structure Light : Prop where
  cont : Continuous G.uncurry
  le (σ) : ∃ C ≥ 0, ∀ s z, σ ≤ s.re → ‖G s z‖ ≤ C * (exp (-d * s.re) * (bell d z.1 * bell d z.2))

def unitaryCharacter₂ (z : ℂ × ℂ) : ℂ := (ℓ z * I).exp

@[simp] theorem norm_unitaryCharacter (z) : ‖unitaryCharacter₂ ℓ z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_unitaryCharacter : Continuous (unitaryCharacter₂ ℓ) := by unfold unitaryCharacter₂; fun_prop

def hat (G : ℂ → ℂ × ℂ → ℂ) (s : ℂ) : ℂ := ∫ z, unitaryCharacter₂ ℓ z * G s z

namespace Light
variable (h : Light d G) (p : 0 < d)
include h p

theorem dominated (s) : ∃ b, Integrable b ∧ ∀ᶠ t in 𝓝 s, ∀ z, ‖unitaryCharacter₂ ℓ z * G t z‖ ≤ b z := by
  obtain ⟨C, pC, le⟩ := h.le (s.re - 1)
  refine ⟨_, (((integrable_bell p).mul_prod (integrable_bell p)).const_mul (exp (-d * (s.re - 1)))).const_mul C,
    ((Complex.continuous_re.tendsto s).eventually_const_le (sub_one_lt _)).mono fun t l z => ?_⟩
  have := mul_pos (bell_pos (d := d) z.1) (bell_pos (d := d) z.2)
  grw [norm_mul, norm_unitaryCharacter, one_mul, le t z l, mul_le_mul_of_nonpos_left l (neg_nonpos.2 p.le)]

omit p in
theorem measurable (s) : AEStronglyMeasurable fun z => unitaryCharacter₂ ℓ z * G s z := ((continuous_unitaryCharacter ℓ).mul (h.cont.uncurry_left s)).aestronglyMeasurable

theorem integrable (s) : Integrable fun z => unitaryCharacter₂ ℓ z * G s z := let ⟨_, i, l⟩ := h.dominated ℓ p s; i.mono' (h.measurable ℓ s) (.of_forall l.self_of_nhds)

theorem continuous : Continuous (hat ℓ G) := continuous_iff_continuousAt.2 fun s => let ⟨_, i, l⟩ := h.dominated ℓ p s
  continuousAt_of_dominated (.of_forall (h.measurable ℓ)) (l.mono fun _ => .of_forall) i (.of_forall fun z => ((h.cont.uncurry_right z).const_mul _).continuousAt)

theorem tendsto : Tendsto (hat ℓ G) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨C, -, le⟩ := h.le 0
  refine squeeze_zero_norm' ((tendsto_comap.eventually_ge_atTop 0).mono fun s l => norm_integral_le_of_norm_le
    ((((integrable_bell p).mul_prod (integrable_bell p)).const_mul (exp (-d * s.re))).const_mul C) (.of_forall fun z => by simpa using le s z l)) ?_
  simp only [integral_const_mul]
  simpa using ((tendsto_exp_atBot.comp ((tendsto_comap (f := Complex.re)).const_mul_atTop_of_neg (neg_lt_zero.2 p))).mul_const _).const_mul C

theorem eq_zero {s} (zero : ∀ ℓ, hat ℓ G s = 0) (z) : G s z = 0 := by
  have e := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ ℂ
  have : FourierTransform.fourier (G s ∘ WithLp.ofLp (p := 2)) = 0 := funext fun w => (fourier_eq' ..).trans <|
    .trans rfl ((e.integral_comp' _).trans (zero ((-2 * π) • (innerSL ℝ).flip w ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.toContinuousLinearMap)))
  have inv := ((h.cont.uncurry_left s).comp (WithLp.prod_continuous_ofLp 2 ℂ ℂ)).fourierInv_fourier_eq
    (e.integrable_comp_of_integrable (by simpa [unitaryCharacter₂] using h.integrable 0 p s)) (this ▸ integrable_zero ..)
  simpa [this, fourierInv_eq] using (congrFun inv (.toLp 2 z)).symm

end Light

end FormsAsCovers.Summit.Tempered.Coef
