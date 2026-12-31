import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.WordsSymbolsDigits

set_option linter.unusedSectionVars false

namespace PadicSections
namespace B
namespace DeviationSymbols

section D
variable {p : ℕ} [Fact p.Prime] {w : ℕ} {Λ : WeightedWordData p w}

noncomputable def LeadingPartOperator (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E) (v j : ℕ)
    (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) : WordCombination₃ Λ.E :=
  (p : ℤ) ^ v • der M f + (p : ℤ) ^ j • wordBracket₂ Λ.x u f

variable (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

end D


section QPs
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F) (gen : Λ.E → F) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

def HasLeadingPart (v j : ℕ) (φ : MulAut F) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ) : Prop :=
  ∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v) ∧
    Φ.sg (w + v) ((gen a)⁻¹ * φ (gen a)) - LeadingPartOperator der v j M u (Finsupp.single [a] 1) ∈
      Fil p Λ.wt (w + v + r)

def ActCl [TopologicalSpace F] : Prop :=
  ∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ),
    r ≤ v → v ≤ w + j → HasLeadingPart Φ gen der v j φ u M →
    ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v) ∧
      Φ.sg (m + v) (f⁻¹ * φ f) - LeadingPartOperator der v j M u (Φ.sg m f) ∈ Fil p Λ.wt (m + v + r)

end QPs

end DeviationSymbols
end B
end PadicSections
