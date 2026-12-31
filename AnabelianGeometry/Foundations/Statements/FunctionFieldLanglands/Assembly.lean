import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
open HE HR B2 Cv
section
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (ka : Type) [Field ka] [Algebra ka K] (C : CoordinateChart K) (S : ValuationSubringSet K) (sq : PadicAlgCl l)
def UniformProductFormula : Prop := ∃ m₀ : Sys C l S → ℕ, ∀ (Rr : Finset (P ka K)) (σ : Sys C l {V | ∃ x ∈ Rr, x.1 = V}), Rr.Nonempty → (∃ V : P ka K, V.1 ∈ S) → (∀ x ∈ Rr, x.1 ∉ S) → σ.c = 1 →
  ∃ (a : P ka K → ℤ) (Y Y' : Sat ka K (PadicAlgCl l)), (∀ x ∈ Rr, (Y x).card ≤ σ.d ∧ (Y' x).card ≤ σ.d ∧ ((Y x).card = σ.d →
      Y x = σ.sat ka x ∧ ∀ s, below s = x.1 → ∀ g : ConstantExtensionFixingSubgroup C σ.c, InertAt (g : GK K) s → σ.ρ g = 1)) ∧
    ∀ W : Sys C l S, W.c = 1 → ∀ m, m₀ W ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∃ B₀ Bw Bd : Multiset (PadicAlgCl l),
      ((σ.sat ka).mul (ch.sat ka)).IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) B₀ 0 ∧
      ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) Bw 0 ∧
      ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).inv.IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) Bd 0 ∧ Bw.card = W.d * B₀.card ∧
      loc l ka Rr (Y.mul ((ch.sat ka).mul (W.sat ka))) ∣ (Bw.map fun b => 1 - Polynomial.C b * X).prod ∧ (∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x) ∧
      Bw.prod = B₀.prod ^ W.d * (D.prod fun x n => (W.sat ka x).prod ^ (σ.d * n)) * ∏ x ∈ Rr, (W.sat ka x).prod ^ a x ∧
      (Bw.map fun b => 1 - Polynomial.C b * X).prod * loc l ka Rr (Y'.mul ((ch.sat ka).mul (W.sat ka))) =
        (Bd.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * X).prod * loc l ka Rr (Y.mul ((ch.sat ka).mul (W.sat ka)))
end
def UniformProductFormulaForAll := All fun l _ ka _ _ _ _ C _ S _ sq => UniformProductFormula l ka C S sq
theorem productFormulaForAll_of (h : UniformProductFormulaForAll) : ProductFormulaForAll := by
  intro l _ ka K _ _ _ C _ S j sq h1 h2 h3 Rr σ a1 a2 a3 a4
  obtain ⟨m₀, hm⟩ := h l ka K C S j sq h1 h2 h3
  obtain ⟨a, Y, Y', hY, hW⟩ := hm Rr σ a1 a2 a3 a4
  exact ⟨a, Y, Y', hY, fun W hc => ⟨m₀ W, hW W hc⟩⟩
def FunctionalEquationFrameImplication : Prop := OmC → CurveSystemFacts → CuspFormHypothesesConjunction → LocalAlgebraFacts → CharacterFacts → UniformProductFormulaForAll → GaloisSupercuspidalForAll true → FiniteSpacesSmallRoots → GodementJacquetCoefficient → FunctionalEquationFrameExists
end PadicSections.G.FunctionFieldLanglands
