import Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.OfSecondHypotheses
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Main
import Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.GaloisOfVojtaInequality

namespace AbelianMotives.ClassicalResults₂.MainTheorems₄.OfGauss
open ShtukaTheory.Abelian

theorem known₂ (h : CanonicalLiftHeight.GaussLog) : Known₂ := ⟨PeriodTheorem.faltings, PeriodTheorem.masserWustholz, CanonicalLiftHeight.canonicalLifts_of_gauss h⟩

end AbelianMotives.ClassicalResults₂.MainTheorems₄.OfGauss
