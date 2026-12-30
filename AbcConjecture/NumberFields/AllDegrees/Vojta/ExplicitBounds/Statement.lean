import AbcConjecture.NumberFields.Vojta.Effective.Statement
import AbcConjecture.NumberFields.AllDegrees.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open NumberField Height MvPolynomial Module AbcNumberFields.V
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded Exceptional Specialises Tangent tangentJac PairBounded CoverBounded)

variable (G : ℕ → ℕ)

def GaussWith : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, GaussHyp.Small β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent ρ x v →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ GaussHyp.Small (β ∘ .inl) (G n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, GaussHyp.blockHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, GaussHyp.blockHeight β x b +
            finrank ℚ F * threshold (G n) F

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
