import AnabelianGeometry.Foundations.Statements.PurityGLn.CuspidalEigensystems
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {r : ℕ}
def BB := ForAllFunctionFieldsAndRanks fun ka K _ _ _ l _ _ r => ∀ (p : ℕ) (S : Finset (P ka K)) (N : OpenNormalSubgroup (GK K)), p.Prime → (p : K) = 0 → ∃ b : ℕ, ∀ (σ : Gal K l r) A io, IsPureOffSet σ S A io →
  (∀ g ∈ ProductFormulaTraceTheory.WildInertiaOver p (B2.sS S), g ∈ N → σ.ρ g = 1) → ∀ B B', A.IsPartialLFunction₄ (B2.sS S) B B' → (∀ x ∈ B, x ∉ B') → B.card ≤ b
def BoundedSeparatedVectorsPacking : Prop := ∀ (X I : Type) [Fintype X] (v : I → X → ℂ) (C : ℝ), (∀ i, ∑ x, ‖v i x‖ ^ 2 ≤ C) → (∀ i j, i ≠ j → 1 ≤ ∑ x, ‖v i x - v j x‖ ^ 2) → Finite I
end PadicSections.G.PurityGeneralLinear
