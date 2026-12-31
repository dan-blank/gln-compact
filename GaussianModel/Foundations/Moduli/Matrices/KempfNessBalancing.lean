import Mathlib

noncomputable section
namespace GaussianFoundations.Moduli.Matrices
open Module Submodule RealInnerProductSpace Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
abbrev HilbertSchmidtOperators := PiLp 2 fun _ : Fin (finrank ℝ E) => E

def op : HilbertSchmidtOperators E ≃ₗ[ℝ] E →L[ℝ] E := WithLp.linearEquiv .. ≪≫ₗ (stdOrthonormalBasis ℝ E).toBasis.constr ℝ ≪≫ₗ LinearMap.toContinuousLinearMap

def pr (U : Submodule ℝ E) : HilbertSchmidtOperators E := .toLp 2 fun i => U.starProjection (stdOrthonormalBasis ℝ E i)

@[simp] theorem orthProj_bot : pr (⊥ : Submodule ℝ E) = 0 := by ext; simp [pr]

def projectionForForm (U : Submodule ℝ E) (g : E ≃ₗ[ℝ] E) : HilbertSchmidtOperators E := pr (U.map g.toLinearMap)

@[simp] theorem projectionAt_bot : projectionForForm (⊥ : Submodule ℝ E) = 0 := by ext1; simp [projectionForForm]

variable (E) in
def gradients : PointedCone ℝ ((E ≃ₗ[ℝ] E) → HilbertSchmidtOperators E) where
  carrier := {M | ∃ (f : (E ≃ₗ[ℝ] E) → ℝ) (B C : ℝ), ∀ g, 0 ≤ f g ∧ ‖M g‖ ≤ B ∧ ∀ (h : E ≃ₗ[ℝ] E) (K : HilbertSchmidtOperators E),
    (∀ x, h x = x + op K x) → ‖op K‖ ≤ 1 / 6 → f (g ≪≫ₗ h) ≤ f g + 2 * ⟪M g, K⟫ + C * ‖op K‖ ^ 2}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  add_mem' := fun ⟨f, B, C, H⟩ ⟨f', B', C', H'⟩ => ⟨f + f', B + B', C + C', fun g =>
    ⟨add_nonneg (H g).1 (H' g).1, norm_add_le_of_le (H g).2.1 (H' g).2.1, fun h K e s => by
      simp only [Pi.add_apply, inner_add_left]; linarith [(H g).2.2 h K e s, (H' g).2.2 h K e s]⟩⟩
  smul_mem' := fun ⟨c, p⟩ M ⟨f, B, C, H⟩ => ⟨fun g => c * f g, c * B, c * C, fun g => by
    simp only [Nonneg.mk_smul, Pi.smul_apply, norm_smul_of_nonneg p, real_inner_smul_left]
    exact ⟨mul_nonneg p (H g).1, by grw [(H g).2.1], fun h K e s => by grw [(H g).2.2 h K e s]; linarith⟩⟩

theorem exists_small {M} (m : M ∈ gradients E) {ε : ℝ} (p : 0 < ε) : ∃ g, ‖M g‖ < ε := by
  obtain ⟨f, B, C, H⟩ := m
  obtain ⟨D, hD⟩ : ∃ D, ∀ g, ‖op (M g)‖ ≤ D := ⟨_, fun g => (op (E := E)).toLinearMap.toContinuousLinearMap.le_opNorm_of_le (H g).2.1⟩
  have ev {a b : ℝ} (h : 0 < b) : ∀ᶠ t in 𝓝[>] 0, t * a < b :=
    ((continuous_id.mul_const a).tendsto' 0 0 (zero_mul a)).eventually_lt_const h |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, t₀ : 0 < t, t₁, t₂⟩ := (eventually_mem_nhdsWithin.and ((ev (a := D) (b := 1 / 6) (by simp)).and (ev (a := |C| * D ^ 2) (pow_pos p 2)))).exists
  by_contra! big
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ g, f g) (show 0 < t * ε ^ 2 by positivity))
  have n : ‖op (-(t • M g))‖ ≤ t * D := by rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg t₀.le]; grw [hD g]
  let h := (ContinuousLinearEquiv.ofUnit (Units.oneSub (-op (-(t • M g))) (by rw [norm_neg]; linarith))).toLinearEquiv
  have h₁ := (H g).2.2 h (-(t • M g)) (fun x => sub_neg_eq_add x _) (by linarith)
  have h₂ := ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun g => (H g).1⟩ (g ≪≫ₗ h)
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h₁
  grw [le_abs_self C, n, ← big g] at h₁
  nlinarith

end GaussianFoundations.Moduli.Matrices
