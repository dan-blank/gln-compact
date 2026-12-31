import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcVojtaHyperbolicity (ht tower)

def EtaleArc : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  EtaleAt T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

variable (b : ℕ) (G : ℕ → ℕ)

end AbcNumberFields.Relative
