import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.ShortPolynomials

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset ComplexConjugate MeasureTheory Filter Topology Classical
open Complex (I)
open scoped Nat

variable {F : Type} [Field F] [NumberField F] {U V : Set (Place F)} {L M N ε δ : ℝ} {f g : Hecke F → ℝ} {μ : Measure (Hecke F)} {𝔪 : Ideal (𝓞 F)}

def Approx (μ : Measure (Hecke F)) (U : Set (Place F)) (L ε : ℝ) (f : Hecke F → ℝ) : Prop := ∃ P ∈ short U L, ∃ R : Hecke F → ℝ,
  (fun ψ => (R ψ : ℂ)) ∈ short U L ∧ (∀ ψ, 1 + ‖Circle.exp (f ψ) - P ψ‖ ≤ R ψ) ∧ ∫ ψ, R ψ ∂μ ≤ ε.exp

theorem Approx.mono (h : Approx μ U L ε f) (s : U ⊆ V) (l : L ≤ M) (e : ε ≤ δ) : Approx μ V M δ f :=
  let ⟨P, p, R, r, a, b⟩ := h
  ⟨P, short_mono p s l, R, short_mono r s l, a, by grw [b, e]⟩

variable [IsProbabilityMeasure μ]

namespace Orthogonal

variable (o : Orthogonal 𝔪 μ N)
include o

theorem add (a : Approx μ U L ε f) (b : Approx μ V M δ g) (d : Disjoint U V) (l : L + M ≤ N) : Approx μ (U ∪ V) (L + M) (ε + δ) fun ψ => f ψ + g ψ := by
  obtain ⟨P, p, R, r, a, i⟩ := a
  obtain ⟨Q, q, T, t, b, j⟩ := b
  refine ⟨_, short_mul p q, fun ψ => R ψ * T ψ, by simpa using short_mul r t, fun ψ => ?_, ?_⟩
  · have (x y : ℂ) : x * y - P ψ * Q ψ = (x - P ψ) * y + x * (y - Q ψ) - (x - P ψ) * (y - Q ψ) := by ring
    refine le_trans ?_ (mul_le_mul (a ψ) (b ψ) (by positivity) (le_trans (by positivity) (a ψ)))
    grw [Circle.exp_add, Circle.coe_mul, this, norm_sub_le, norm_add_le]
    simp only [norm_mul, Circle.norm_coe]
    linarith
  · have := o.mul r t d l
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_inj] at this
    rw [this, Real.exp_add]
    exact mul_le_mul i j (integral_nonneg fun ψ => le_trans (by dsimp; positivity) (b ψ)) (by positivity)

theorem sum {L ε : ℕ → ℝ} {f : ℕ → Hecke F → ℝ} {n : ℕ} (p : ∀ i, 0 ≤ L i) (l : ∑ i ∈ range n, L i ≤ N)
    (h : ∀ i, L i ≤ N → Approx μ {v ∈ U | level v = i} (L i) (ε i) (f i)) :
    Approx μ {v ∈ U | level v < n} (∑ i ∈ range n, L i) (∑ i ∈ range n, ε i) fun ψ => ∑ i ∈ range n, f i ψ := by
  induction n with
  | zero => exact ⟨_, short_const le_rfl 1, fun _ => 1, short_const le_rfl _, by simp, by simp⟩
  | succ n i =>
    simp only [sum_range_succ] at l ⊢
    exact (o.add (i (by linarith [p n])) (h n (by linarith [sum_nonneg (s := range n) fun i _ => p i])) (by grind) l).mono
      (by rintro v (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨a, by omega⟩) le_rfl le_rfl

variable {s : Finset (Place F)} {X : Place F → Hecke F → ℝ} {b : Place F → ℝ} (p : 0 ≤ L)
  (h : ∀ v ∈ s, (fun ψ => (X v ψ : ℂ)) ∈ short {v} L ∧ ∫ ψ, X v ψ ∂μ = 0 ∧ ∀ ψ, |X v ψ| ≤ b v)
include p h

omit p h

end Orthogonal

end SteinbergRankThree.Analysis.Phase
