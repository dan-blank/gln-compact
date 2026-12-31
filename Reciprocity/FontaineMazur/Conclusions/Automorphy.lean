import Reciprocity.FontaineMazur.Automorphy.Conditional.Main
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.BadPrimes
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Reciprocity.FontaineMazur.Character.Main
import Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Functoriality.SmallRank.Assembly.CuspForms.Main

instance FontaineMazurTheory.Automorphy.borrowed : FontaineMazurTheory.Automorphy.Borrowed :=
  ⟨FontaineMazurTheory.Automorphy.Fields.monomialArtin_of_towers SolubleTowers.towers, UnitaryTraceFormula.galWeak, fun E _ _ cm _ => ((RamanujanSelberg.main ℚ).2.2.2.2 E).2 (.inr cm)⟩
