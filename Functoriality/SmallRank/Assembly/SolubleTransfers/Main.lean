import Functoriality.SmallRank.Assembly.SolubleTransfers.EulerFactorInduction
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.DeterminantCharacters
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Functoriality.SmallRank.LFunctions.SatoTate.HeckeCharacterSatake
import Functoriality.SmallRank.Assembly.SolubleTransfers.RankOneConverse
import Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ConjugateSystems
namespace SolubleTowers
open M N
theorem M.s1 : OneVariableTwistSeparation := sep1 I Z ws syA art algebraicTwistSeparation_holds Sh.xG twF exactLifts de
theorem mixedTransfers' : MixedTransfers := M.mt M.s1
theorem strongInside' : StrongInside := M.si M.s1
theorem all : BaseChange ∧ Towers ∧ Radical ∧ ArtinInside ∧ DedekindInside ∧ NonNormal ∧ TensorAll ∧ MixedTransfers ∧
    StrongInside ∧ TemperedAll :=
  ⟨baseChange, towers, radical', artinIn, dedekindIn, nonNormal, tensorAll', mixedTransfers', strongInside', temperedAll'⟩
end SolubleTowers
