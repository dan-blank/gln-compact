import ForMathlib.Complex.Holomorphic.QParameter
import ForMathlib.Complex.Uniformization.Surface
import ForMathlib.Group.CuspedFuchsianFamily

open Complex Filter Function Matrix.SpecialLinearGroup Metric Set Topology UpperHalfPlane
open scoped Manifold MatrixGroups Real

namespace UpperHalfPlane

def deckGroup {α : Type*} (p : ℍ → α) : Subgroup SL(2, ℝ) where
  carrier := {γ | ∀ z, p (γ • z) = p z}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ z := by rw [mul_smul, hγ, hδ]
  inv_mem' {γ} hγ z := by rw [← hγ, smul_inv_smul]

theorem coe_toSL2R_smul (w z : ℍ) : ((w.toSL2R • z : ℍ) : ℂ) = w.im * z + w.re := by
  have sq : (√w.im : ℂ) ^ 2 = w.im := mod_cast Real.sq_sqrt w.im_pos.le
  have ne : (√w.im : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 w.im_pos).ne'
  simp [coe_specialLinearGroup_apply, ← sq, field]

open ComplexConjugate

variable (w z : ℍ)

theorem sub_conj_ne_zero : z - conj (w : ℂ) ≠ 0 :=
  ne_of_apply_ne Complex.im (by simpa using (add_pos z.im_pos w.im_pos).ne')

noncomputable def cayley : ℂ := (z - w) / (z - conj (w : ℂ))

@[simp] theorem cayley_self : w.cayley w = 0 := by simp [cayley]

theorem norm_cayley : ‖w.cayley z‖ = Real.tanh (dist z w / 2) := by
    simp [cayley, tanh_half_dist, dist_eq_norm]

theorem norm_cayley_lt_one : ‖w.cayley z‖ < 1 := (w.norm_cayley z).trans_lt (Real.tanh_lt_one _)

theorem cayley_mem_ball : w.cayley z ∈ ball 0 1 := mem_ball_zero_iff.2 (w.norm_cayley_lt_one z)

theorem cayley_injective : Injective w.cayley := fun z z' eq ↦ UpperHalfPlane.ext <| by
  grind [cayley, w.sub_conj_ne_zero z, w.sub_conj_ne_zero z', w.sub_conj_ne_zero w]

variable {w z} in
@[simp] theorem cayley_eq_zero_iff : w.cayley z = 0 ↔ z = w :=
  w.cayley_injective.eq_iff' w.cayley_self

theorem mdifferentiable_cayley : MDiff w.cayley :=
  (mdifferentiable_coe.sub mdifferentiable_const).div
    (mdifferentiable_coe.sub mdifferentiable_const)
    w.sub_conj_ne_zero

theorem im_inverse_cayley_pos {u : ℂ} (hu : u ∈ ball 0 1) :
    0 < ((w - conj (w : ℂ) * u) / (1 - u)).im := by
  have lt : normSq u < 1 := by simpa [← Complex.sq_norm] using hu
  rw [div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 (by aesop)))
  simp
  nlinarith [w.im_pos, normSq_apply u]

theorem exists_cayley_smul_eq_mul {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ γ : SL(2, ℝ), ∀ z : ℍ, w.cayley (γ • z) = c * I.cayley z := by
  obtain ⟨j, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have unit : normSq j = 1 := by simpa [← Complex.sq_norm] using hc
  let γ : SL(2, ℝ) := ⟨!![j.re, j.im; -j.im, j.re], by simpa [normSq_apply] using unit⟩
  have affine (v : ℍ) : w.cayley (w.toSL2R • v) = (v - Complex.I) / (v + Complex.I) := by
    rw [← mul_div_mul_left _ _ (ofReal_ne_zero.2 w.im_ne_zero), cayley, coe_toSL2R_smul]
    congr 1 <;> simp [Complex.ext_iff, mul_add, mul_sub]
  refine ⟨w.toSL2R * γ, fun z ↦ ?_⟩
  let p : ℂ := γ 0 0 * z + γ 0 1
  let q : ℂ := γ 1 0 * z + γ 1 1
  have ne : q ≠ 0 := denom_ne_zero γ z
  have numerator : p - q * .I = j * (z - .I) := by apply Complex.ext <;> simp [p, q, γ] <;> ring
  have denominator : p + .I * q = j⁻¹ * (z + .I) := by
    apply Complex.ext <;> simp [p, q, γ, unit] <;> ring
  calc w.cayley ((w.toSL2R * γ) • z) = (p / q - .I) / (p / q + .I) := by
        simp [mul_smul, affine, coe_specialLinearGroup_apply, p, q]
    _ = (p - q * .I) / (p + .I * q) := by
        rw [div_sub' ne, div_add' _ _ _ ne, div_div_div_cancel_right₀ ne]
    _ = j ^ 2 * I.cayley z := by simp [numerator, denominator, mul_div_mul_comm, cayley, sq]

end UpperHalfPlane

variable {f : ℍ → ℂ} {φ ψ : ℍ → ℍ} {w : ℍ}

open ComplexConjugate in
theorem MDifferentiable.exists_comp_cayley (hf : MDiff f) (w : ℍ) :
    ∃ h, DifferentiableOn ℂ h (ball 0 1) ∧ h ∘ w.cayley = f := by
  let g (u : ℂ) : ℂ := (w - conj (w : ℂ) * u) / (1 - u)
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    .fun_div (by fun_prop) (by fun_prop) fun u hu ↦ sub_ne_zero.2 fun eq ↦ by simp [← eq] at hu
  have inverse (z : ℍ) : g (w.cayley z) = z := by
    grind [cayley, w.sub_conj_ne_zero z, w.sub_conj_ne_zero w]
  refine ⟨(f ∘ ofComplex) ∘ g, ?_, funext (by simp [inverse])⟩
  exact (UpperHalfPlane.mdifferentiable_iff.1 hf).comp hg fun _ ↦ w.im_inverse_cayley_pos

section Extremal

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p q : S} {F L : S → ℍ}

variable (p F) in
structure IsExtremalAt : Prop where
  mdifferentiable : MDiff F
  eq_of_apply_eq {x : S} : F x = F p → x = p
  exists_eq_mul {L : S → ℍ} : MDiff L →
    ∃ k : S → ℂ, MDiff k ∧ ∀ x, ‖k x‖ ≤ 1 ∧ (L p).cayley (L x) = k x * (F p).cayley (F x)

end Extremal

namespace Complex

end Complex

namespace UpperHalfPlane

variable {z w : ℍ}

variable (u z : ℍ)

def shift : ℍ := ⟨u + z, add_pos u.im_pos z.im_pos⟩

@[simp] theorem coe_shift : (u.shift z : ℂ) = u + z := rfl

@[simp] theorem shift_im : (u.shift z).im = u.im + z.im := rfl

end UpperHalfPlane

namespace UpperHalfPlane

variable {α : Type*} (p : ℍ → α) {g g' : SL(2, ℝ)} {z : ℍ} {η : ℝ}

def scalingMatrices : Set SL(2, ℝ) := {g | (deckGroup fun w ↦ p (g⁻¹ • w)).HasWidthOneCusp}

variable {p}

variable (hg : g ∈ scalingMatrices p) (hg' : g' ∈ scalingMatrices p)
include hg hg'

omit hg hg'

end UpperHalfPlane
