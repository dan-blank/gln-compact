import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace FormalSeriesDifferenceOperators
variable {n : ℕ}

abbrev A (n : ℕ) := Module.End ℂ (W n → ℂ)

def sh (w : W n) : A n where
  toFun c β := c (β - w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mu (q : W n → ℤ) : A n where
  toFun c β := (q β : ℂ) * c β
  map_add' _ _ := by funext β; simp [mul_add]
  map_smul' _ _ := by funext β; simp; ring

@[simp] theorem sh_apply (w : W n) (c : W n → ℂ) (β : W n) : sh w c β = c (β - w) := rfl
@[simp] theorem mu_apply (q : W n → ℤ) (c : W n → ℂ) (β : W n) : mu q c β = (q β : ℂ) * c β := rfl

end FormalSeriesDifferenceOperators
end SchurFunctorLifts
end
end
