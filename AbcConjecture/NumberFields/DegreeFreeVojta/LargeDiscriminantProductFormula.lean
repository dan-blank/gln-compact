import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main
import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement
import AbcConjecture.NumberFields.Vojta.Cover.Statement
import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.Statement

noncomputable section
namespace AbcNumberFields.Free
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity V
open AbcFoundations.JetTheory (Kb)

structure Chart (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  generates : IntermediateField.adjoin E {θ} = ⊤
  coordinates : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

def Approximation : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

end AbcNumberFields.Free
