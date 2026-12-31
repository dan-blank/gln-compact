import Functoriality.SmallRank.Statements.MaassForms.Classical
section
open UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
def IsSmoothOnUpperHalfPlane (f : ℍ → ℂ) : Prop := ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
theorem isOpenU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
theorem coe_ofComplex_of_im_pos {w : ℂ} (h : 0 < w.im) : ((ofComplex w : ℍ) : ℂ) = w := by
  rw [ofComplex_apply_of_im_pos h]
theorem IsSmoothOnUpperHalfPlane.at {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) {w : ℂ} (hw : 0 < w.im) : ContDiffAt ℝ ∞ (f ∘ ofComplex) w :=
  h.contDiffAt (isOpenU.mem_nhds hw)
theorem IsSmoothOnUpperHalfPlane.cont {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) : Continuous f := by
  have : f = (f ∘ ofComplex) ∘ ((↑) : ℍ → ℂ) := by ext z; simp
  rw [this]
  exact h.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos
theorem ev_line (z : ℍ) (u : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, 0 < ((z : ℂ) + t * u).im := by
  have c : Continuous fun t : ℝ => (z : ℂ) + t * u := by fun_prop
  exact c.continuousAt.preimage_mem_nhds (isOpenU.mem_nhds (by simpa using z.im_pos))
theorem directionalDeriv_eq_fderiv {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) (z : ℍ) :
    dd u f z = fderiv ℝ (f ∘ ofComplex) z u := by
  have d := ((h.at z.im_pos).differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => (z : ℂ) + t * u) u 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add (z : ℂ)
  exact (d.comp_hasDerivAt_of_eq 0 l (by simp)).deriv
theorem dd_comp_ofComplex_eq_fderiv {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) {w : ℂ} (hw : 0 < w.im) :
    (dd u f ∘ ofComplex) w = fderiv ℝ (f ∘ ofComplex) w u := by
  simp only [Function.comp_apply, directionalDeriv_eq_fderiv h, coe_ofComplex_of_im_pos hw]
theorem IsSmoothOnUpperHalfPlane.dd {f : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (u : ℂ) : IsSmoothOnUpperHalfPlane (dd u f) := by
  refine ContDiffOn.congr ?_ fun w hw => dd_comp_ofComplex_eq_fderiv h u hw
  exact ((h.fderiv_of_isOpen isOpenU (m := ∞) (by simp)).clm_apply contDiffOn_const)
theorem IsSmoothOnUpperHalfPlane.add {f g : ℍ → ℂ} (h : IsSmoothOnUpperHalfPlane f) (h' : IsSmoothOnUpperHalfPlane g) : IsSmoothOnUpperHalfPlane fun z => f z + g z := ContDiffOn.add h h'
theorem IsSmoothOnUpperHalfPlane.sum {ι : Type} (s : Finset ι) {f : ι → ℍ → ℂ} (h : ∀ i, IsSmoothOnUpperHalfPlane (f i)) :
    IsSmoothOnUpperHalfPlane fun z => ∑ i ∈ s, f i z := ContDiffOn.sum (f := fun i => f i ∘ ofComplex) fun i _ => h i
theorem conj_T_pow_mem_Gamma {N : ℕ} (g : SL(2, ℤ)) (k : ℕ) : g * ModularGroup.T ^ (N * k) * g⁻¹ ∈ Gamma N := by
  refine (Gamma_normal N).conj_mem _ ?_ g
  rw [pow_mul]
  refine pow_mem ?_ k
  simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl
end MaassForm
end
end
section
open UpperHalfPlane CongruenceSubgroup Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
theorem T_pow_smul (h : ℕ) (z : ℍ) : ModularGroup.T ^ h • z = (h : ℝ) +ᵥ z := by
  simpa using modular_T_zpow_smul z h
end MaassForm
end
end
