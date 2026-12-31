import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GaloisLifts.TameLevel.Lo
open WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (G Zb IsFrob)
open DworkFamily.St (Ql)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open PhiModuleTheory.N (rkP)
variable {x : WeilDeligneTheory.Pt} {n p : ℕ} [Fact p.Prime]

theorem parameterCharacter_shift (c : ℝ) (φ : WeilDeligneTheory.Par x) (g : G) : chP x (shift c φ) g = chP x φ g * nrm x.k x.P c g := by
  suffices chP x (shift c φ) = chP x φ * nrm x.k x.P c from congrFun this g
  rw [chP, chP, SymmetricPowerDeduction.Loc.shift, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, WeilDeligneTheory.seg, mul_assoc, Finset.sum_mul, ← nrm_add weil x]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  push_cast; ring

variable {ρ : Rp (GLv (Fin n) x.v)}

end ArtinAllFields.GaloisLifts.TameLevel.Lo
