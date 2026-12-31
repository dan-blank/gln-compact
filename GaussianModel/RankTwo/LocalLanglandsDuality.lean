import GaussianModel.RankTwo.CombinedTheorems
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Main

set_option autoImplicit false

namespace Collection.Top

theorem localLanglands_duality_hypotheses : GeneralLinearForms.LocalLanglandsComparisonSteps.Given where
  transfers := transfers
  recs := LocalLanglandsTheory.localGlobal.1
  compatibility D h k _ A n ρ a := ⟨((LocalLanglandsTheory.localGlobal.2 D h).1 k A n ρ a).temperedFin, ((LocalLanglandsTheory.localGlobal.2 D h).1 k A n ρ a).fin⟩
  down := RamanujanSelberg.down
  hkL := RamanujanSelberg.hkL
  satU := RamanujanSelberg.satakeLocalComponentProperties_holds
  locD := RamanujanSelberg.linkedFormLocalComparison_holds

end Collection.Top
