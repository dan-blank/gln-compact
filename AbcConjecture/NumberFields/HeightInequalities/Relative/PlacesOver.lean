import AbcConjecture.NumberFields.TorusDescent.Saturation
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality

noncomputable section
namespace AbcNumberFields.Relative
open NumberField IsDedekindDomain Module

namespace PlacesOver

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
def primeBelow (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot

instance liesOver_primeBelow (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (primeBelow K w).asIdeal := ⟨rfl⟩

end PlacesOver

end AbcNumberFields.Relative
