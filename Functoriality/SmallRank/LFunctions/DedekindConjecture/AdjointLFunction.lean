import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.LFunctions.DedekindConjecture.ZetaTranslates
import Functoriality.SmallRank.LFunctions.ArtinConjecture.GodementJacquet
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.FromCohomology
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace DedekindConjecture
namespace ZetaTranslates
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl)

theorem parameterLFactorInv_bind {l : SymmetricPowerDeduction.Loc} {X : Type} (S : Multiset X) (f : X → l.Par) (s : ℂ) :
    ParameterLFactorInv (S.bind f) s = (S.map fun p => ParameterLFactorInv (f p) s).prod := by
  simp only [ParameterLFactorInv, Multiset.map_bind, Multiset.prod_bind]

end ZetaTranslates
end DedekindConjecture
