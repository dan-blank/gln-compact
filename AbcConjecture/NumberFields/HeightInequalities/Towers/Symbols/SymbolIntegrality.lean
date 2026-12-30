module
public import AbcConjecture.NumberFields.TorusDescent.Saturation
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SymbolDegrees

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
namespace SymbolIntegers
open Polynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws

variable {σ : Type}

def ScaledSmall (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧ AbcNumberFields.V.EffectiveHeightInequalities.Bounded s F

theorem ScaledSmall.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : ScaledSmall D x s q) (hs : s ≤ s') :
    ScaledSmall D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, bounded_mono hs hb⟩

end SymbolIntegers
end AbcNumberFields.TorusTowers
