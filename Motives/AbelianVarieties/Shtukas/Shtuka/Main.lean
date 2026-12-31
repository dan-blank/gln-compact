import Motives.AbelianVarieties.Shtukas.Shtuka.Existence
import Motives.AbelianVarieties.Shtukas.Shtuka.FrobeniusTranslation
import Motives.AbelianVarieties.Shtukas.Shtuka.ShortCondition
import Motives.AbelianVarieties.Shtukas.Shtuka.OutgoingMorphisms
import Motives.AbelianVarieties.Shtukas.Shtuka.HorizontalShift
import Motives.AbelianVarieties.Shtukas.Shtuka.LocalStructure
import Motives.AbelianVarieties.Shtukas.Shtuka.EveryPrime
import Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfModulus
import Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationHasShtuka

namespace ShtukaTheory.Shtuka
variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory] [Nakayama] [ShortTheorem] (W : HeightedPlaceSystem) [W.HasScaling]

instance hasSteps : HasSteps W where
  steps hV hs l := ⟨(HasCore.core hV hs l).toOut hV hs l, local_of hV hs l, fun j _ => HasHorizon.shifts j hV hs l⟩

instance hasShtukas : W.HasShtukas where
  facts := facts
  zFacts := zFacts
  changes := changes W

end ShtukaTheory.Shtuka
