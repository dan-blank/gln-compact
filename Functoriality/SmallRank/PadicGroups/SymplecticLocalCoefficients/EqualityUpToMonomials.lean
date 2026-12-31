import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.SimpleReflection
import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.SL2Embedding
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.GenericTransfer
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymmetricPowerDeduction SymmetricPowerDeduction.Loc LocalCoefficients.SymplecticLocalCoefficients₂ LocalHarmonicAnalysis.MirabolicRankinSelberg WeilDeligneTheory
open SymplecticTransfer hiding dualP
open AutomorphicComparison (Rp GLv)
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
variable {x : Pt} {n : ℕ} {t : Fin n → ℂˣ}
theorem L_unr {φ : Par x} (h : Unr φ) (s : ℂ) : ParameterLFactorInv φ s = ((sat φ).map fun a => 1 - a * (qv x.v : ℂ) ^ (-s)).prod := by
  rw [ParameterLFactorInv, sat, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have := h a ha
  simp only [locOf, Function.comp] at this ⊢
  rw [if_pos this.2, this.1, Lc.q_eq, mul_assoc, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by have := GaloisRepresentationBasics.q_pos x; exact_mod_cast this.ne'))]
  congr 3; simp
end LocalCoefficients.SymplecticLocalCoefficients
end
end
