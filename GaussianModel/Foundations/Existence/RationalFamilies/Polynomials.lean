import GaussianModel.Foundations.Existence.Defs

noncomputable section
namespace GaussianFoundations.Existence
open Filter Finset
variable {V W U α : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] {D E : ℕ} {f g : ℂ → V}

theorem generic_eval {q : Polynomial ℂ} (h : q ≠ 0) : ∀ᵍ t, q.eval t ≠ 0 := cocountable_le_cofinite (Polynomial.eventually_cofinite_not_isRoot h)

namespace IsPoly

theorem congr (h : IsPoly D f) (e : ∀ t, f t = g t) : IsPoly D g := funext e ▸ h
theorem monomial {i : ℕ} (l : i ≤ D) (v : V) : IsPoly D fun t => t ^ i • v := ⟨fun j => if j = i then v else 0, by simp [l]⟩
@[simp] theorem const (v : V) : IsPoly D fun _ => v := by simpa using monomial D.zero_le v
theorem id : IsPoly 1 fun t : ℂ => t := by simpa using monomial (le_refl 1) (1 : ℂ)
theorem map {F : Type*} [FunLike F V W] [LinearMapClass F ℂ V W] (h : IsPoly D f) (φ : F) : IsPoly D fun t => φ (f t) :=
  let ⟨a, e⟩ := h; ⟨fun i => φ (a i), by simp [e]⟩
theorem add (h : IsPoly D f) (k : IsPoly D g) : IsPoly D fun t => f t + g t :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := k; ⟨a + b, by simp [e, e', sum_add_distrib]⟩
theorem sum {s : Finset α} {f : α → ℂ → V} (h : ∀ a ∈ s, IsPoly D (f a)) : IsPoly D fun t => ∑ a ∈ s, f a t :=
  (sum_induction f (IsPoly D) (fun _ _ => add) (const 0) h).congr fun _ => sum_apply ..

@[elab_as_elim] theorem induction {p : (ℂ → V) → Prop} (h : IsPoly D f) (monomial : ∀ i ≤ D, ∀ v : V, p fun t => t ^ i • v)
    (add : ∀ f g, p f → p g → p fun t => f t + g t) : p f := by
  obtain ⟨a, e⟩ := h
  convert sum_induction_nonempty (fun i (t : ℂ) => t ^ i • a i) p add nonempty_range_add_one fun i m => monomial i (mem_range_succ_iff.1 m) _
  ext; simp [e]

theorem mono (h : IsPoly D f) (l : D ≤ E) : IsPoly E f := h.induction (fun _ m => monomial (m.trans l)) fun _ _ => add

theorem bilin (h : IsPoly D f) {g : ℂ → W} (k : IsPoly E g) (B : V →ₗ[ℂ] W →ₗ[ℂ] U) : IsPoly (D + E) fun t => B (f t) (g t) := by
  obtain ⟨a, e⟩ := h; obtain ⟨b, e'⟩ := k
  refine (sum fun j n => sum fun i m => monomial (add_le_add (mem_range_succ_iff.1 m) (mem_range_succ_iff.1 n)) (B (a i) (b j))).congr fun t => ?_
  simp [e, e', smul_sum, smul_smul, pow_add, mul_comm]

section
variable {R : Type*} [Ring R] [Algebra ℂ R] {f g : ℂ → R}

theorem mul (h : IsPoly D f) (k : IsPoly E g) : IsPoly (D + E) fun t => f t * g t := h.bilin k (.mul ℂ R)
theorem const_mul (h : IsPoly D f) (x : R) : IsPoly D fun t => x * f t := h.map (LinearMap.mulLeft ℂ x)

end

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℂ → V}

end IsPoly

variable {N : Type} [TracialVonNeumannAlgebra N] {f g : ℂ → N}

theorem IsPoly.isFraction (h : IsPoly D f) : IsFraction D f := ⟨f, 1, h, by simp⟩

namespace IsFraction

@[simp] theorem const (x : N) : IsFraction D fun _ => x := (IsPoly.const x).isFraction
theorem mono (h : IsFraction D f) (l : D ≤ E) : IsFraction E f := let ⟨p, q, h, e⟩ := h; ⟨p, q, h.mono l, e⟩

theorem mul (h : IsFraction D f) (k : IsFraction E g) : IsFraction (D + E) fun t => f t * g t :=
  let ⟨_, _, h, n, e⟩ := h; let ⟨_, _, k, n', e'⟩ := k; ⟨_, _, h.mul k, mul_ne_zero n n', by simp [e, e', smul_smul]⟩

theorem map {N' : Type} [TracialVonNeumannAlgebra N'] {F : Type*} [FunLike F N N'] [LinearMapClass F ℂ N N'] (h : IsFraction D f) (φ : F) :
    IsFraction D fun t => φ (f t) := let ⟨_, q, h, n, e⟩ := h; ⟨_, q, h.map φ, n, by simp [e]⟩

end IsFraction
end GaussianFoundations.Existence
