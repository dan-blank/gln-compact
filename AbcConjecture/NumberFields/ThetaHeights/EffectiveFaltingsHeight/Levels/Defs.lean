module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.FaltingsHeightExplicit

open MvPolynomial Matrix

def SiegelReductionAt (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsReducedPoint c (symplecticAction γ τ)

def SiegelReductionWith (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ SiegelReductionAt g (c g)

end AbcNumberFields.ThetaHeights.FaltingsHeightExplicit
