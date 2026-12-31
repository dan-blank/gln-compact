import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData Filter AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Arc
variable {K : Fld} [NumberField K] [IsCMField K] {n : ℕ}
theorem central_exponent_zero_of_RACSDC {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) : Cen π.1 0 := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (IsCMField.complexConj K).toRingEquiv).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have := π.dual.cen_unique (h.2 ▸ h1) (π.cen_dual hs)
  rwa [show s = 0 by linear_combination this / 2] at hs
end UnitaryTraceComparison.Arc
end
end
