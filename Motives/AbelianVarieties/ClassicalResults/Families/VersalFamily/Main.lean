import Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.VersalFamilies.Main
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ComplexFibres
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.Moduli
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.WeilPairingGalois
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.Rigidity
import Motives.AbelianVarieties.ClassicalResults.Families.Properties.Monodromy

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.VersalFamily

theorem nonempty_witness : Nonempty (Witness 2 3) := witness_holds 2 3 (by decide) (AppellHumbert₂.witness_appellHumbert (by decide))

end AbelianMotives.ClassicalResults₂.VersalFamily
