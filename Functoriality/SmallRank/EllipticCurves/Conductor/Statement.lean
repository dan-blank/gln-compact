import Functoriality.SmallRank.Statements.EllipticCurves.HasseWeilConductorRealExponents
import Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity
abbrev nP {k : Fld} [NumberField k] (v : Pl k) : ℤ := WeilDeligneTheory.nPsi (ptV k v) (WeilDeligneTheory.psi (ptV k v))
def HasEpsilonExponent₂ {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (v : Pl k) (m : ℝ) : Prop :=
  ∃ c : ℂ, ∀ s, WeilDeligneTheory.epsPsi (ptV k v) (WeilDeligneTheory.psi (ptV k v)) (Cusp.par (ptV k v) π) s =
    c * ((ptV k v).q : ℂ) ^ (-((m : ℂ) * s))
def Match {k : Fld} [NumberField k] (W : WeierstrassCurve k) (π : Cusp k (Fin 2)) : Prop :=
  QuaternionJacquetLanglands.IsWeightTwo π ∧ π.IsCC (Hecke.one k) ∧ ∀ v, Good W v → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = sE W v
end TotallyRealModularity
