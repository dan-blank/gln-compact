import AnabelianGeometry.Foundations.NumberFields.JacobiSums.Logarithm

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open NumberField Filter

def IsExpSeriesSum {Ω : Type} [NontriviallyNormedField Ω] (x U : Ω) : Prop := HasSum (fun j : ℕ => x ^ j / (j.factorial : Ω)) U
def B1 : Prop := ForCompleteUltrametricFields fun p Ω _ => (∀ x : Ω, ‖x‖ ≤ ‖(p : Ω)‖ ^ 2 → (∀ j : ℕ, ‖x ^ j / (j.factorial : Ω)‖ ≤ ‖(p : Ω)‖ ^ j) ∧ (∃ U, IsExpSeriesSum x U) ∧ ∀ y U V, ‖y‖ ≤ ‖(p : Ω)‖ ^ 2 → IsExpSeriesSum x U → IsExpSeriesSum y V → IsExpSeriesSum (x + y) (U * V)) ∧
  ∀ u x : Ω, IsPadicLogLimit p u x → ∀ᶠ k : ℕ in atTop, ‖(p : Ω) ^ k * x‖ ≤ ‖(p : Ω)‖ ^ 2 ∧ IsExpSeriesSum ((p : Ω) ^ k * x) (u ^ p ^ k)
def B2 : Prop := ForCompleteUltrametricFields fun p Ω _ => ∀ (I : Type) [Fintype I] (c ψ U : I → Ω) (T S z : ℕ), (∀ i, ‖c i‖ ≤ 1 ∧ ‖ψ i‖ ≤ ‖(p : Ω)‖ ^ 2 ∧ IsExpSeriesSum (ψ i) (U i)) → (∀ t < T, ∀ s < S, ∑ i, c i * ψ i ^ t * U i ^ s = 0) →
  ‖∑ i, c i * U i ^ z‖ ≤ ‖(p : Ω)‖ ^ (T * S)
def B3 : Prop := ForCompleteUltrametricFields fun _ Ω _ => ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* Ω) (a : 𝓞 L), ‖σ a‖ ≤ 1 ∧ (a ≠ 0 → 1 ≤ ‖σ a‖ * house (a : L) ^ Module.finrank ℚ L)
end BrumerPadicLogarithms
end G
end PadicSections
