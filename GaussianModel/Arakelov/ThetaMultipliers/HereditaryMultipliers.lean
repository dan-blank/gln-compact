import GaussianModel.Arakelov.ThetaMultipliers.Main
import GaussianModel.Arakelov.ThetaMultipliers.Existence.Main
import GaussianModel.Arakelov.ThetaMultipliers.Existence.UltrapowerSolutions
import GaussianModel.Cohomology.GenericBundles.CorankLimits.OppositeHardField
import GaussianModel.Varieties.Pascal.Basic

namespace Arakelov.Theta
open GaussianVarieties GaussianFoundations.Laurent

instance (R : Type) [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] [Solvable R] : Multipliers R :=
  ⟨fun | 0 => ⟨_, Exist.exists_point R⟩ | _ + 1 => Exist.exists_tate R⟩

end Arakelov.Theta
