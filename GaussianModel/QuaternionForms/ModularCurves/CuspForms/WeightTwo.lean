import GaussianModel.QuaternionForms.ModularCurves.CuspForms.AtkinLehnerCosets

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm Manifold Topology

variable {N M Q p q : ℕ} {A B W : Mat} {f g : ℍ → ℂ}

def gl (A : Mat) : GL (Fin 2) ℝ := if h : A.det = 0 then 1 else .mkOfDetNeZero (A.map (↑)) (by rwa [← Int.cast_det, Int.cast_ne_zero])

theorem gl_apply (h : 0 < A.det) (i j) : gl A i j = A i j := by simp [gl, h.ne']

theorem det_gl (h : 0 < A.det) : (gl A).1.det = A.det := by simp [Matrix.det_fin_two, gl_apply h]

theorem det_mul_pos (hA : 0 < A.det) (hB : 0 < B.det) : 0 < (A * B).det := by rw [Matrix.det_mul]; positivity

theorem gl_mul (hA : 0 < A.det) (hB : 0 < B.det) : gl (A * B) = gl A * gl B := by
  ext; simp [gl_apply (det_mul_pos hA hB), Matrix.mul_apply, gl_apply hA, gl_apply hB]

theorem gl_coe (γ : SL(2, ℤ)) : gl γ.1 = Matrix.SpecialLinearGroup.mapGL ℝ γ := by ext; simp [gl_apply]

def den (A : Mat) (τ : ℍ) : ℂ := A 1 0 * τ + A 1 1

theorem denom_gl (h : 0 < A.det) (τ : ℍ) : denom (gl A) τ = den A τ := by simp [denom, den, gl_apply h]

theorem coe_act (h : 0 < A.det) (τ : ℍ) : ((gl A • τ : ℍ) : ℂ) = (A 0 0 * τ + A 0 1) / den A τ := by
  rw [coe_smul_of_det_pos (by simpa [det_gl h]), denom_gl h]
  simp [num, gl_apply h]

def sl (A : Mat) : Module.End ℂ (ℍ → ℂ) where
  toFun f τ := f (gl A • τ) * (A.det / den A τ ^ 2)
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp [mul_assoc]

theorem sl_apply (τ : ℍ) : sl A f τ = f (gl A • τ) * (A.det / den A τ ^ 2) := rfl

theorem sl_eq (h : 0 < A.det) : sl A f = f ∣[(2 : ℤ)] gl A := by
  ext
  simp [sl_apply, ModularForm.slash_apply, σ, det_gl h, h, denom_gl h, abs_of_pos, div_eq_mul_inv, mul_assoc, zpow_ofNat]

theorem sl_mul (hA : 0 < A.det) (hB : 0 < B.det) : sl (A * B) f = sl B (sl A f) := by
  rw [sl_eq hA, sl_eq hB, sl_eq (det_mul_pos hA hB), gl_mul hA hB, SlashAction.slash_mul]

theorem IsAtkinLehnerMatrix.pos (h : IsAtkinLehnerMatrix N Q W) (hQ : 0 < Q := by simp) : 0 < W.det := by simpa [h.det]

def tame : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | MDiff f ∧ ∃ C, ∀ τ : ℍ, τ.im * ‖f τ‖ ≤ C}
  zero_mem' := ⟨mdifferentiable_const, 0, by simp⟩
  add_mem' := fun ⟨h, C, hC⟩ ⟨k, D, hD⟩ => ⟨h.add k, C + D, fun τ => by grw [Pi.add_apply, norm_add_le, mul_add, hC, hD]⟩
  smul_mem' := fun c _ ⟨h, C, hC⟩ => ⟨h.const_smul c, ‖c‖ * C, fun τ => by grw [Pi.smul_apply, norm_smul, mul_left_comm, hC]⟩

theorem sl_tame (hf : f ∈ tame) (h : 0 < A.det) : sl A f ∈ tame := by
  refine ⟨sl_eq h ▸ hf.1.slash _ _, hf.2.imp fun C hC τ => le_of_eq_of_le ?_ (hC (gl A • τ))⟩
  simp [im_smul_eq_div_normSq, sl_apply, det_gl h, denom_gl h, Complex.normSq_eq_norm_sq]
  ring

theorem tame_zero (hf : f ∈ tame) : IsZeroAtImInfty f :=
  let ⟨C, hC⟩ := hf.2
  squeeze_zero_norm (fun τ => (le_div_iff₀' τ.im_pos).2 (hC τ)) ((tendsto_const_nhds (x := C)).div_atTop tendsto_comap)

def cusp (N : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ tame ∧ ∀ γ, IsAtkinLehnerMatrix N 1 γ → sl γ f = f}
  zero_mem' := by simp
  add_mem' h k := ⟨add_mem h.1 k.1, fun γ hγ => by rw [map_add, h.2 γ hγ, k.2 γ hγ]⟩
  smul_mem' c _ h := ⟨tame.smul_mem c h.1, fun γ hγ => by rw [map_smul, h.2 γ hγ]⟩

def toCuspForm [NeZero N] (hf : f ∈ cusp N) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, h, rfl⟩
    rw [← gl_coe, ← sl_eq (by simp), hf.2 _ (.of_det γ.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 h)))]
  holo' := hf.1.1
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isZeroAt_iff_forall_SL2Z hc).2 fun γ _ => ?_
    have := tame_zero (sl_tame hf.1 (A := γ.1) (by simp))
    rwa [sl_eq (by simp), gl_coe] at this

def hecke (N q : ℕ) : Module.End ℂ (ℍ → ℂ) := ∑ i ∈ cosets N q, sl (heckeMatrix q i)

abbrev up (p : ℕ) := sl (heckeMatrix p none)

theorem IsAtkinLehnerMatrix.mul (hA : IsAtkinLehnerMatrix (M * p) M A) (hB : IsAtkinLehnerMatrix (M * p) p B) : IsAtkinLehnerMatrix (M * p) (M * p) (A * B) := by
  refine ⟨by simp [hA.det, hB.det], ?_, ?_, ?_⟩ <;> rw [mul_entry]
  · exact (mul_dvd_mul hA.a hB.a).add (hB.c.mul_left _)
  · exact (hA.c.mul_right _).add (hB.c.mul_left _)
  · exact (hA.c.mul_right _).add (mul_dvd_mul hA.d hB.d)

end QuaternionForms.Modular.Forms
