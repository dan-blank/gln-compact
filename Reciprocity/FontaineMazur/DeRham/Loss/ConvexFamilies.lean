import Reciprocity.FontaineMazur.Ground.Product.Projection

noncomputable section

open Filter Topology Set CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Loss

variable {X : Type*} [CatZeroCone X] {K : Type} [Fintype K]

theorem coneAdd_left (a b : ℝ≥0) (x y : X) : x ∔ (a • x ∔ b • y) = (1 + a) • x ∔ b • y := by
  rw [← smul_coneAdd_smul, one_smul]
  refine (coneAdd_assoc_of_additive ?_).symm
  have := smul_coneAdd_smul 1 a x
  rw [one_smul] at this
  simp only [this, EuclideanCone.inner_smul_right]; push_cast; linarith

theorem of_halves {p : ℝ≥0 → ℝ≥0 → Prop} (closed : IsClosed {x : ℝ≥0 × ℝ≥0 | p x.1 x.2}) (start : p 1 0)
    (left : ∀ s t, p s t → p (2⁻¹ * (1 + s)) (2⁻¹ * t)) (right : ∀ s t, p s t → p (2⁻¹ * s) (2⁻¹ * (1 + t)))
    {s t : ℝ≥0} (sum : s + t = 1) : p s t := by
  have near (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, ∃ a b, p a b ∧ |s - a| ≤ 2⁻¹ ^ n ∧ (a + b : ℝ) = 1 := by
    induction n with
    | zero => exact fun s h => ⟨1, 0, start, abs_le.2 (by constructor <;> simp <;> linarith [h.1, h.2]), by simp⟩
    | succ n ih =>
      rintro s ⟨h₀, h₁⟩
      rcases le_total s 2⁻¹ with le | le
      · obtain ⟨a, b, h, near, e⟩ := ih (2 * s) ⟨by linarith, by linarith⟩
        refine ⟨_, _, right a b h, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> push_cast [pow_succ] <;> linarith [abs_le.1 near]
      · obtain ⟨a, b, h, near, e⟩ := ih (2 * s - 1) ⟨by linarith, by linarith⟩
        refine ⟨_, _, left a b h, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> push_cast [pow_succ] <;> linarith [abs_le.1 near]
  have sum : (s + t : ℝ) = 1 := mod_cast sum
  refine (Metric.mem_of_closed' closed (a := (s, t))).2 fun ε pos => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos two_inv_lt_one
  obtain ⟨a, b, h, near, e⟩ := near n s ⟨s.2, by linarith [t.coe_nonneg]⟩
  refine ⟨(a, b), h, max_lt (near.trans_lt hn) (show |(t - b : ℝ)| < ε from abs_lt.2 ⟨?_, ?_⟩)⟩ <;> linarith [abs_le.1 near]

end FontaineMazurTheory.DeRham.Loss
