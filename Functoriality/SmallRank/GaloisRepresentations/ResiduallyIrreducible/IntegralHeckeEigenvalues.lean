import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.IntegralHeckeEigenvalues
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.ClassSet
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.LatticeCocompactness
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.Main
import Functoriality.SmallRank.PadicGroups.TemperedGL2.CharacterProducts
import Functoriality.SmallRank.PadicGroups.TemperedGL2.AtkinOperatorPrincipalSeries
import Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.Crystallinity
import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.FrobeniusApproximation
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreFiniteFlat
import Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace TotallyRealModularity.IntegralHeckeEigenvalues₂
namespace HeckeEigenvalueIntegrality₃

theorem ex_prime {K : Type} [Field K] [NumberField K] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal := by
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  refine ⟨ringChar (𝓞 K ⧸ w.asIdeal), CharP.char_is_prime (𝓞 K ⧸ w.asIdeal) _, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

end HeckeEigenvalueIntegrality₃
end TotallyRealModularity.IntegralHeckeEigenvalues₂
end
end
