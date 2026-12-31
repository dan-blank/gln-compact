import AutomorphicForms.UnramifiedPlaces.Tempered
import AutomorphicForms.UnramifiedPlaces.FromAlmostAllPrimes

open NumberField Filter

namespace UnramifiedPlaces
open GeneralLinearForms.SatakeSystemBackground

theorem temperedOffLevel : TemperedOffLevel := fun v pr out => tempered v pr out

end UnramifiedPlaces
